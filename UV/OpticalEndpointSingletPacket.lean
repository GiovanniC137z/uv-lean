import UV.OpticalEndpointPower
import UV.OpticalEndpointReadout

/-! A time- and radius-dependent normalized field packet. Its Wilson degree is explicit. A scalar endpoint has degree zero because its factor of optical length is already in the readout. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

structure MovingPacket where
  value : ℝ→ℝ→Photon→ℂ
  m : Measurable (fun u : ℝ × ℝ × Photon=>value u.1 u.2.1 u.2.2)
  c : ∀ z,Continuous (fun u : ℝ × ℝ=>value u.1 u.2 z)
  small : ∀ r∈Ioc (0:ℝ) 1, ∀ t,(∫⁻ z,‖value r t z‖ₑ^2 ∂photonLaw)≤1

namespace Model
variable {cal : Bool} (M : Model cal)

def packed (U : MovingPacket) (d : ℕ) (p : M.Path) (t : ℝ) (z : Photon) :=
  (M.pulse (p.val t):ℂ)^d*U.value (p.val t) t z

theorem packed_m {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {t : Ω→ℝ} {z : Ω→Photon}
    (hp : Measurable p) (ht : Measurable t) (hz : Measurable z) (U : MovingPacket) (d : ℕ) :
    Measurable (fun u=>M.packed U d (p u) (t u) (z u)) := by
  have h:=M.eval_m hp ht
  exact ((Complex.measurable_ofReal.comp (M.pulse_cont.measurable.comp h)).pow_const d).mul
    (U.m.comp (h.prodMk (ht.prodMk hz)))

theorem packed_c (p : M.Path) (z : Photon) (U : MovingPacket) (d : ℕ) :
    Continuous (fun t=>M.packed U d p t z) :=
  ((Complex.continuous_ofReal.comp (M.pulse_cont.comp p.val.continuous)).pow d).mul
    ((U.c z).comp (p.val.continuous.prodMk continuous_id))

theorem packed_cost (p : M.Path) (t : ℝ) (r : p.val t ∈ Ioc (0:ℝ) 1)
    (U : MovingPacket) (d : ℕ) :
    (∫⁻ z,‖M.packed U d p t z‖ₑ^2 ∂photonLaw)≤1 := by
  refine (lintegral_mono fun z=>pow_le_pow_left' ?_ 2).trans (U.small _ r t)
  rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,packed,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (M.pulse_pos r.1).le]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (M.pulse_pos r.1).le (M.comparison r).2.2))

end Model

end UV.OpticalMoment
