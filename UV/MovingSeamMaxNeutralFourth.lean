import UV.MovingSeamMaxUniform
import UV.MovingSeamMaxRatio

/-! The neutral fourth displacement estimate extends to every smooth radial test with the same second power of the time step. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
namespace Probe
variable (P : Probe)

open private UV.OpticalPairVolume.pair_interior from UV.NeutralTipHeatIncrement

theorem fourth_int (ht : 0 < t) :
    Integrable (fun q => (q.2-q.1)^4) (neutralGroundPairLaw t) := by
  letI := neutral_ground_pair_probability ht
  refine Integrable.of_bound ((measurable_snd.sub measurable_fst).pow_const _).aestronglyMeasurable 1 ?_
  filter_upwards [UV.OpticalPairVolume.pair_interior t] with q hq
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hq.1.2,hq.2.1],by linarith [hq.1.1,hq.2.2]⟩)

theorem neutral_fourth (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ T →
      Fourth (neutralGroundPairLaw t) P.H.f (C*t^2) := by
  obtain ⟨C,hC,hc⟩ := neutral_ground_fourth_increment T
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=0) (b:=1)).exists_bound_of_continuousOn P.cq.continuousOn
  refine ⟨D^4*C,by positivity,fun t ht hl => ?_⟩
  letI := neutral_ground_pair_probability ht
  have hi := ((test_small P.H).move.pow 4).integrable (neutralGroundPairLaw t)
  have hh := (fourth_int ht).const_mul (D^4)
  refine (integral_mono_ae hi hh ?_).trans ?_
  · filter_upwards [UV.OpticalPairVolume.pair_interior t] with q hq
    have hb := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (P.dp x).hasDerivWithinAt) hD (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hq.2)
    have hu := pow_le_pow_left₀ (norm_nonneg _) hb 4
    change (P.H.f q.2 - P.H.f q.1)^4 ≤ _
    rw [P.read _ hq.1,P.read _ hq.2]
    simpa only [Real.norm_eq_abs,mul_pow,Even.pow_abs (by norm_num : Even 4)] using hu
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc t ht hl) (by positivity)

end Probe

end UV.MovingChargedDepth.Maximal
