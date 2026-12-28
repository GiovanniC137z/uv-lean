import UV.OpticalEndpointRotorMark
import UV.OpticalEndpointSingletScale

/-! Spatial support and exact unscaled norm of a harmonic mark. Its norm is independent of the normal coordinate, including at split endpoint times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open Rotor

variable {V : ℝ}

def harmonic (V : ℝ) (_r t : ℝ) (z : Photon) :=
  if z.1=0 then Rotor.wave V (M.clip t) z.2 else 0

theorem harmonic_m (V : ℝ) :
    Measurable (fun u : ℝ × ℝ × Photon=>M.harmonic V u.1 u.2.1 u.2.2) :=
  Measurable.ite (measurable_snd.snd.fst (measurableSet_singleton 0))
    ((mark_m.comp ((M.clip_m.comp measurable_snd.fst).prodMk measurable_snd.snd.snd.neg)).div
      measurable_const) measurable_const

theorem harmonic_c (V : ℝ) (z : Photon) :
    Continuous (fun u : ℝ × ℝ=>M.harmonic V u.1 u.2 z) := by
  by_cases a : z.1=0
  · simp only [harmonic,if_pos a,Rotor.wave]
    exact ((mark_c (-z.2)).comp (continuous_const.min (continuous_const.max continuous_snd))).div_const _
  simp only [harmonic,if_neg a]
  exact continuous_const

theorem harmonic_norm (hV : 0<V) (r t : ℝ) :
    (∫⁻ z,‖M.harmonic V r t z‖ₑ^2 ∂photonLaw) = ENNReal.ofReal (M.clip t/V) := by
  have m : Measurable (M.harmonic V r t) :=
    (M.harmonic_m V).comp (f:=fun z=>(r,t,z)) (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [lintegral_prod _ (m.enorm.pow_const 2).aemeasurable,lintegral_count,
    tsum_eq_single 0 (fun k hk=>by simp [harmonic,hk])]
  simpa only [harmonic,if_pos rfl] using wave_mass hV (M.clip_in t).1

theorem harmonic_packet (hV : 0<V) :
    ∃ U : MovingPacket,∀ r t z,
      (sqrt (M.T/V):ℂ)*U.value r t z=M.harmonic V r t z := by
  have p:=M.ht
  have h : 0<sqrt (M.T/V):=by positivity
  have a : ∀ r∈Ioc (0:ℝ) 1,∀ t,
      (∫⁻ z,‖M.harmonic V r t z‖ₑ^2 ∂photonLaw)≤ENNReal.ofReal (sqrt (M.T/V)^2) := by
    intro r _ t
    rw [M.harmonic_norm hV,sq_sqrt (by positivity)]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (M.clip_in t).2 hV.le)
  exact ⟨MovingPacket.rescale _ (M.harmonic_m V) (M.harmonic_c V) h a,MovingPacket.restore _ _ _ _ _⟩

end Model

end UV.OpticalMoment
