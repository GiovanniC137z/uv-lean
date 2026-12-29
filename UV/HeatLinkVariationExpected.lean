import UV.HeatLinkVariationMean

/-! The true Hessian is integrable for the normalized full-box source. The central quotient converges in expectation. No independent-background approximation is made. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 500000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {b : Frame}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
  (u : Sample) (hu : Summable fun i => u i ^ 2)

open UV.PhotonLimit
def fieldHess (hr : 0 < R) (ha : 0 < a) (m e : ℝ) (u : Sample) (x : Sample) :=
  second (realField hr ha x) (read hr ha u) e ha m

theorem quotient_meas {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (h : AEStronglyMeasurable f μ) (c : ℝ) :
    AEStronglyMeasurable (fun x => f x / c) μ := by
  simp_rw [div_eq_mul_inv]
  exact h.mul aestronglyMeasurable_const

include hR hu

theorem measurable_delta (t : ℝ) :
    AEStronglyMeasurable (actualDiff hr ha m e u t) (Volume.density hr hR ha m e).lawMeasure :=
  (aestronglyMeasurable_of_tendsto_ae atTop
    (fun s => (stencil_meas (m:=m) hr hR ha e u t s).aestronglyMeasurable)
    (stencil_limit hr hR ha e u hu t)).mono_ac (Volume.density hr hR ha m e).ac

include hm in
theorem integrable_hessian :
    Integrable (fieldHess hr ha m e u) (Volume.density hr hR ha m e).lawMeasure := by
  haveI := (Volume.density hr hR ha m e).probability
  refine (integrable_const (weak a hm e * free u)).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
      (f:=fun t x => actualDiff hr ha m e u t x / t^2)
      (fun t => quotient_meas (measurable_delta (m:=m) hr hR ha e u hu t) (t^2))
      (ae_of_all _ fun x => ratio (realField hr ha x) (read hr ha u) e ha)
  rw [Real.norm_eq_abs]
  exact (maxwell_hessian hr hR ha hm e u hu _).2.2

include hm in
theorem derivative_limit :
    Tendsto (fun t => (∫ x, actualDiff hr ha m e u t x
      ∂(Volume.density hr hR ha m e).lawMeasure)/t^2) (𝓝[≠] (0:ℝ))
      (𝓝 (∫ x,fieldHess hr ha m e u x ∂(Volume.density hr hR ha m e).lawMeasure)) := by
  haveI := (Volume.density hr hR ha m e).probability
  simp_rw [←integral_div]
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun t x => actualDiff hr ha m e u t x / t^2) (fun _ => weak a hm e * filtered a R u)
    (Eventually.of_forall fun t => quotient_meas (measurable_delta (m:=m) hr hR ha e u hu t) (t^2))
    ?_ (integrable_const _) (ae_of_all _ fun x => ratio (realField hr ha x) (read hr ha u) e ha)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have z := sq_pos_of_ne_zero (show t ≠ 0 from ht)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs,abs_div,abs_of_pos z,div_le_iff₀ z]
  exact all_modes hr hR ha hm e u hu (realField hr ha x) t

theorem expected_hessian (w : weak a hm e ≤ 1/8) :
    |(∫ x,fieldHess hr ha m e u x ∂(Volume.density hr hR ha m e).lawMeasure) -
      e^2 * hess ha m (read hr ha u)| ≤ loss a hm * e^4 * free u := by
  have h := quadratic_charge (log_smooth (m:=m) ha (read hr ha u)) e
  refine le_of_tendsto ((derivative_limit hr hR ha hm e u hu).sub h).abs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have z := sq_pos_of_ne_zero (show t ≠ 0 from ht)
  rw [←sub_div,abs_div,abs_of_pos z,div_le_iff₀ z]
  exact mean_diff hr hR ha hm e u hu w t


end UV.HeatBulk.Variation
