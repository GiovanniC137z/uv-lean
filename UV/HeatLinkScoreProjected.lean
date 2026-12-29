import UV.HeatLinkScoreMeasurable

/-! Both finite-dimensional integration-by-parts identities and the normalized score bound for the physical heat-link Maxwell marginal. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton.Periodic
open UV.HeatBulk.Variation
variable {a m R : ℝ}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
  (s : Finset MeanZeroMode) (u : Harmonics.Slots s → ℝ)

include hR
theorem first_jet (x : Sample) :
    S hr ha m e s u x * (Volume.tilt hr hR ha e m s).f x =
      iteratedDeriv 1 (W hr ha m e s u x) 0 := by
  rw [at_panel hr hR ha e s u,S,speed_formula]
  exact div_mul_cancel₀ _ (zero_lt_one.trans_le (weight_positive ..)).ne'

theorem second_jet (x : Sample) :
    (H hr ha m e s u x + S hr ha m e s u x ^ 2) * (Volume.tilt hr hR ha e m s).f x =
      iteratedDeriv 2 (W hr ha m e s u x) 0 := by
  rw [at_panel hr hR ha e s u,H,S,hessian_formula,sub_add_cancel]
  exact div_mul_cancel₀ _ (zero_lt_one.trans_le (weight_positive ..)).ne'

include hm in
theorem hessian_limit :
    let P := Volume.tilt hr hR ha e m s
    Tendsto (fun t => (∫ x, changeLog (W hr ha m e s u) t x ∂P.lawMeasure)/t^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ x,H hr ha m e s u x ∂P.lawMeasure)) := by
  dsimp only
  haveI := (Volume.tilt hr hR ha e m s).probability
  simp_rw [←integral_div]
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun t x => changeLog (W hr ha m e s u) t x/t^2)
    (fun _ => weak a hm e * power u) (Eventually.of_forall fun t =>
      ((measurable_log hr hR ha e s u t).div_const _).aestronglyMeasurable) ?_
    (integrable_const _) (ae_of_all _ (diff_limit hr ha e s u))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ae_of_all _ (log_bound hr hR ha hm e s u (show t≠0 from ht))

theorem projected :
    Moments (Volume.tilt hr hR ha e m s) (reading s u) (S hr ha m e s u)
      (H hr ha m e s u) (power u) (weak a hm e) := by
  haveI := (Volume.tilt hr hR ha e m s).probability
  refine moments _ (actual_balance hr hR ha hm e s u) (at_panel hr hR ha e s u)
    (centered hr hR ha e s m u) (first_jet hr hR ha e s u) (second_jet hr hR ha e s u)
    ?_ ?_ (hessian_limit hr hR ha hm e s u)
  · exact (integrable_const _).mono' (measurable_second hr hR ha e s u).aestronglyMeasurable
      (ae_of_all _ (H_bound hr hR ha hm e s u))
  apply (integrable_const (cap (frame hr) ha m e (face hr a s u).M 1 ^ 2)).mono'
    ((measurable_score hr hR ha e s u).pow_const _).aestronglyMeasurable
  exact ae_of_all _ fun x => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (S_bound hr ha e s u x) _)


end UV.HeatBulk.Score
