import UV.HeatLinkVariationData
import UV.HeatLinkVariationLimits
import UV.HeatBulkHessian

/-! Compute the exact directional budgets on each finite Fourier panel, with the same scale and normalization on all larger panels. -/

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

theorem subsum (s : Finset MeanZeroMode) {p : ModeSlot 4 → ℝ}
    (hp : Summable p) (hn : ∀ i, 0 ≤ p i) :
    (∑ i : Slots s, p (embed s i)) ≤ ∑' i,p i := by
  rw [←Finset.sum_image (embed_inj s).injOn]
  exact hp.sum_le_tsum _ (fun i _ => hn i)

include hu
theorem cut_power (s : Finset MeanZeroMode) :
    power (cut s (raw u)) ≤ free u := by
  simp only [power,slot_read]
  exact subsum s hu (fun _ => sq_nonneg _)

include hr ha

theorem cut_filtered (s : Finset MeanZeroMode) :
    metric (sampling a R (fun i : s => i.val)) (cut s (raw u)) ≤ filtered a R u := by
  simp only [metric,slot_read]
  exact subsum s (cost_sum hr ha u hu) (chargeCost_nn u)

def read (hr : 0 < R) (ha : 0 < a) (u : Sample) := realField hr ha (raw u)

theorem cut_limit :
    UniformField (fun s => truncated hr a s (raw u)) atTop (read hr ha u) :=
  physical_limit hr ha _ (raw_regular u hu)

include hR in
theorem panels (F : Connection (frame hr)) (s : Finset MeanZeroMode) (t : ℝ) :
    |difference F (truncated hr a s (raw u)) e ha m t| ≤
      weak a hm e * filtered a R u * t^2 := by
  let k := fun i : s => i.val
  have h := screened (a:=a) hr k (cut s (raw u)) Subtype.val_injective
  refine (difference_bound F e ha hR hm h t).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cut_filtered hr ha u hu s) (weak_nn hm e))
  unfold weak coefficient
  linarith only [mul_nonneg (sq_nonneg e) (cost_nn (a:=a) (R:=R) k (cut s (raw u)))]


end UV.HeatBulk.Variation
