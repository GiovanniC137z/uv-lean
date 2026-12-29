import UV.HeatLinkScoreExhaust

/-! The score and Hessian converge for almost every background. The score has a fixed-volume bound and the curvature bound is independent of the volume. -/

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
  (u : Sample) (hu : Summable fun i => u i ^ 2)

def score (hr : 0 < R) (ha : 0 < a) (m e : ℝ) (u : Sample) (x : Sample) :=
  speed (realField hr ha x) (read hr ha u) e ha m

def ceiling (hr : 0 < R) (ha : 0 < a) (m e : ℝ) (u : Sample) :=
  cap (frame hr) ha m e (1+(read hr ha u).M) 1

include hu
theorem scores_bounded : ∀ᶠ s in atTop, ∀ x,
    ‖S hr ha m e s (cut s (raw u)) x‖ ≤ ceiling hr ha m e u := by
  filter_upwards [bounded_eventually (read hr ha u) (cut_limit hr ha u hu)] with s ht
  exact fun x => speed_bound (truncated hr a s x) (truncated hr a s (raw u)) e ha
    (add_nonneg zero_le_one (read hr ha u).hm) ht

include hR

theorem hessians_bounded (s : Finset MeanZeroMode) (x : Sample) :
    ‖H hr ha m e s (cut s (raw u)) x‖ ≤ weak a hm e * free u :=
  (H_bound hr hR ha hm e s _ x).trans
    (mul_le_mul_of_nonneg_left (cut_power u hu s) (weak_nn hm e))

theorem score_limit :
    ∀ᵐ x ∂commonGaussian 4, Tendsto (fun s => S hr ha m e s (cut s (raw u)) x)
      atTop (𝓝 (score hr ha m e u x)) :=
  regular_ae.mono fun x hx =>
    speeds _ _ e ha (physical_limit hr ha x hx) (cut_limit hr ha u hu) (period_gap hr hR)

theorem second_limit_field :
    ∀ᵐ x ∂commonGaussian 4, Tendsto (fun s => H hr ha m e s (cut s (raw u)) x)
      atTop (𝓝 (fieldHess hr ha m e u x)) :=
  regular_ae.mono fun x hx =>
    hessians _ _ e ha (physical_limit hr ha x hx) (cut_limit hr ha u hu) (period_gap hr hR)

theorem score_lp :
    MemLp (score hr ha m e u) 2 (Volume.density hr hR ha m e).lawMeasure := by
  haveI := (Volume.density hr hR ha m e).probability
  have j := aestronglyMeasurable_of_tendsto_ae atTop
    (fun s => (measurable_score (m:=m) hr hR ha e s (cut s (raw u))).aestronglyMeasurable)
    (score_limit hr hR ha e u hu)
  refine MemLp.of_bound (j.mono_ac (Volume.density hr hR ha m e).ac)
    (cap (frame hr) ha m e (read hr ha u).M 1) ?_
  exact ae_of_all _ fun x => speed_bound (realField hr ha x) (read hr ha u) e ha
    (read hr ha u).hm (read hr ha u).hb


end UV.HeatBulk.Score
