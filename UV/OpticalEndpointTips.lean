import UV.OpticalEndpointSingletPacket
import UV.OpticalEndpointBulkPacket
import UV.OpticalEndpointReadout
import UV.OpticalEndpointPower
import UV.OpticalEndpointPaired

/-! Both orientations of the two physical photon half-lines. A prepared photon test is an arbitrary measurable one-particle packet of unit or smaller norm, with scaling restored by linearity. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

structure Packet where
  f : Photon→ℂ
  m : Measurable f
  paid : (∫⁻ z,‖f z‖ₑ^2 ∂photonLaw)≤1

inductive Tip where
  | space
  | gauss
  | test (f : Packet)
  | bulk (f : NormalPacket)
  | moving (U : MovingPacket) (d : ℕ)

namespace Model
variable {cal : Bool} (M : Model cal)
open Tip

def capacity := 1+M.AT+2*π*M.AC
theorem capacity_one : 1≤M.capacity := (le_add_of_nonneg_right M.AT_pos.le).trans
  (le_add_of_nonneg_right (mul_nonneg (by positivity) M.AC_pos.le))
def lineCost : Power := Power.linear M.capacity (zero_le_one.trans M.capacity_one)

def halfG (p : M.Path) (t : ℝ) (z : Photon) : ℂ :=
  if z.1=0 then 0 else M.primitive p t z / (‖M.momentum z.1‖:ℂ)
def tip (p : M.Path) (t : ℝ) (z : Photon) : Tip→ℂ
  | space | bulk _ => (M.trans (p.val t) z:ℂ)*UV.openingFourierWave z.2 t
  | gauss => M.halfG p t z
  | test f => f.f z
  | moving U d => M.packed U d p t z
def face (e : Bool) (p : M.Path) (t : ℝ) (z : Photon) (a : Tip) : ℂ :=
  if e then conj (M.tip p t z a) else M.tip p t z a

theorem space_norm (p : M.Path) (t : ℝ) (z : Photon) :
    ‖M.tip p t z space‖=M.trans (p.val t) z := by
  rw [tip,norm_mul,UV.opening_fourier_wave_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (M.trans_nn _ _)]

theorem gauss_norm (p : M.Path) (t : ℝ) (z : Photon) :
    ‖M.tip p t z gauss‖=M.coulomb p t z := by
  rw [tip,halfG,coulomb]
  split
  · exact norm_zero
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

theorem face_norm (e : Bool) (p : M.Path) (t : ℝ) (z : Photon) (a : Tip) :
    ‖M.face e p t z a‖=‖M.tip p t z a‖ := by
  cases e <;> simp [face]

theorem face_m {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {t : Ω→ℝ} {z : Ω→Photon}
    (hp : Measurable p) (ht : Measurable t) (hz : Measurable z) (a : Tip) (e : Bool) :
    Measurable (fun u=>M.face e (p u) (t u) (z u) a) := by
  have h : Measurable (fun u=>M.tip (p u) (t u) (z u) a) := by
    cases a with
    | space | bulk _ =>
      exact (Complex.continuous_ofReal.measurable.comp (M.trans_m hp ht hz)).mul
        (wave_m hz.snd ht)
    | gauss =>
      exact Measurable.ite ((measurableSet_singleton (0:Site)).preimage hz.fst)
        measurable_const ((M.primitive_m hp ht hz).div
          (Complex.continuous_ofReal.measurable.comp (M.waveNumber hz)))
    | test f => exact f.m.comp hz
    | moving U d => exact M.packed_m hp ht hz U d
  cases e
  · exact h
  · exact continuous_star.measurable.comp h

theorem face_cost {p : M.Path} (hp : M.inside p) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T)
    (a : Tip) (e : Bool) :
    (∫⁻ z,‖M.face e p t z a‖ₑ^2 ∂photonLaw)≤M.pay M.lineCost p := by
  rw [lineCost,pay_linear]
  have c:=M.capacity_one
  have b:=M.size_one p
  have h:=M.AT_pos
  have g:=M.AC_pos
  cases a with
  | space | bulk _ =>
    change (∫⁻ z,‖M.face e p t z space‖ₑ^2 ∂photonLaw)≤_
    simp only [←ofReal_norm_eq_enorm,face_norm,space_norm,←ENNReal.ofReal_pow (M.trans_nn _ _)]
    refine (M.transverse _ ⟨p.property t ht,hp t ht⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (M.transPrice_bound (p:=p) ht).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity : 0≤2*π) g.le))) (M.size_nn p))
  | gauss =>
    simp only [←ofReal_norm_eq_enorm,face_norm,gauss_norm,←ENNReal.ofReal_pow (M.coulomb_nn _ _ _)]
    refine (M.temporal p ht).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_add_of_nonneg_left (add_nonneg zero_le_one h.le))
      (M.size_B p) (M.B_nonneg p) (zero_le_one.trans c)
  | moving U d =>
    have hw (z : Photon) : ‖M.face e p t z (moving U d)‖ₑ=‖M.packed U d p t z‖ₑ := by
      rw [←ofReal_norm_eq_enorm,face_norm,tip,ofReal_norm_eq_enorm]
    simp only [hw]
    exact (M.packed_cost p t ⟨p.property t ht,hp t ht⟩ U d).trans
      (ENNReal.one_le_ofReal.mpr (one_le_mul_of_one_le_of_one_le c b))
  | test f =>
    have hw (z : Photon) : ‖M.face e p t z (test f)‖ₑ=‖f.f z‖ₑ := by
      rw [←ofReal_norm_eq_enorm,face_norm,tip,ofReal_norm_eq_enorm]
    simp only [hw]
    exact f.paid.trans (ENNReal.one_le_ofReal.mpr (one_le_mul_of_one_le_of_one_le c b))

end Model

end UV.OpticalMoment
