import UV.HeatLinkVariationDelta
import UV.HeatLinkVariationWeighted

/-! Pass the mixed fourth-difference estimate to the infinite photon field and an unrestricted square-summable direction before taking the derivative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {b : Frame}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
  (u : Sample) (hu : Summable fun i => u i ^ 2)


def loss (a : ℝ) (hm : 0 < m) := Volume.error a hm (budget_nn (a:=a))
theorem loss_nn : 0 ≤ loss a hm := error_nn hm _

include hR hu
theorem vacuum_limit (t : ℝ) :
    Tendsto (fun s => vacuumDiff ha m e t (truncated hr a s (raw u))) atTop
      (𝓝 (vacuumDiff ha m e t (read hr ha u))) := by
  have h (r : ℝ) := log_limit (period_gap hr hR) ha r m (cut_limit hr ha u hu)
  exact ((h (e*t)).add (h (e* -t))).sub ((h 0).const_mul 2)

include hm in
theorem mean_limit (t : ℝ) :
    Tendsto (fun s => ∫ x,stencil hr ha m e u t s x ∂(Volume.tilt hr hR ha e m s).lawMeasure)
      atTop (𝓝 (∫ x,actualDiff hr ha m e u t x ∂(Volume.density hr hR ha m e).lawMeasure)) := by
  apply weighted_limit hr hR ha e (integrable_const (weak a hm e * filtered a R u * t^2))
    (fun s => (stencil_meas hr hR ha e u t s).aestronglyMeasurable)
    (fun s => ae_of_all _ (stencil_size hr hR ha hm e u hu t s))
  exact stencil_limit hr hR ha e u hu t

theorem mean_diff (w : weak a hm e ≤ 1/8) (t : ℝ) :
    |(∫ x,actualDiff hr ha m e u t x ∂(Volume.density hr hR ha m e).lawMeasure) -
      vacuumDiff ha m e t (read hr ha u)| ≤ loss a hm * e^4 * free u * t^2 := by
  refine le_of_tendsto' ((mean_limit hr hR ha hm e u hu t).sub
    (vacuum_limit hr hR ha e u hu t)).abs fun s => ?_
  let k := fun i : s => i.val
  haveI := (Volume.tilt hr hR ha e m s).probability
  have h := Volume.mark hr hR ha hm e k (cut s) (cut s (raw u))
    (cut_law s).measurable Subtype.val_injective (clocks hr hR ha hm e s w) t
  rw [at_zero hr hR] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cut_power u hu s) (mul_nonneg (loss_nn (a:=a) hm) (by positivity))) (sq_nonneg _))


end UV.HeatBulk.Variation
