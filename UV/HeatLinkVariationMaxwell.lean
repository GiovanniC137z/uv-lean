import UV.HeatLinkVariationPanels

/-! Both real log Hessian inequalities in Maxwell unit-variance coordinates, with no finite-dimensional projection remaining. -/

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
variable (F : Connection (frame hr))
include hR hu

theorem all_modes (t : ℝ) :
    |difference F (read hr ha u) e ha m t| ≤ weak a hm e * filtered a R u * t^2 := by
  have h := difference_limit (constant F atTop) (cut_limit hr ha u hu) (period_gap hr hR) e m ha t
  exact le_of_tendsto' h.abs (fun s => panels hr hR ha hm e u hu F s t)

theorem maxwell_hessian :
    ContDiff ℝ ∞ (potential F (read hr ha u) e ha m) ∧
    |second F (read hr ha u) e ha m| ≤ weak a hm e * filtered a R u ∧
    |second F (read hr ha u) e ha m| ≤ weak a hm e * free u := by
  have h : |second F (read hr ha u) e ha m| ≤ weak a hm e * filtered a R u := by
    refine le_of_tendsto (ratio F (read hr ha u) e ha).abs ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have z := sq_pos_of_ne_zero (show t ≠ 0 from ht)
    rw [abs_div,abs_of_pos z,div_le_iff₀ z]
    exact all_modes hr hR ha hm e u hu F t
  exact ⟨smooth F _ e ha,h,h.trans (mul_le_mul_of_nonneg_left
    (contraction hr ha u hu) (weak_nn hm e))⟩


end UV.HeatBulk.Variation
