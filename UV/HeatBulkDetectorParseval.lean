import UV.HeatBulkQuarter

/-! Exact diagonal summation of the covariance by a common exhaustion of real modes. No interchange of two conditionally summable infinite series. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Lattice Action PhotonLimit
open scoped Classical
namespace Detector
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
variable (k:MeanZeroMode) (x y v w:V)

theorem diagonal {I E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v:I→E} {s t:E} (hu:HasSum u s) (hv:HasSum v t)
    (h:∀ i j,j≠i→⟪u i,v j⟫=0):HasSum (fun i=>⟪u i,v i⟫) ⟪s,t⟫:=by
  unfold HasSum at *
  refine (hu.inner (𝕜:=ℝ) hv).congr fun d=>?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi (fun j _ hj=>h i j hj)]

theorem orth {l:MeanZeroMode} (h:l≠k):⟪wire k v,wire l w⟫=0:=by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr (g:=fun _:Key=>(0:ℝ)) ?_).trans tsum_zero
  intro i
  rw [wire_read,wire_read]
  split
  next a=>rw [if_neg (fun b=>h (b.1.symm.trans a.1)),inner_zero_right]
  exact inner_zero_left _

theorem sq_sum {f:MeanZeroMode→V} {X:Input}
    (s:HasSum (fun j=>wire j (f j)) X):HasSum (fun j=>‖f j‖^2) (‖X‖^2):=by
  simpa only [real_inner_self_eq_norm_sq,wire_norm] using diagonal s s (fun _ _ h=>orth _ _ _ h)

theorem controlled {f:MeanZeroMode→V} {X:Input} {K D:ℝ}
    (s:HasSum (fun j=>wire j (f j)) X) {w:MeanZeroMode→ℝ}
    (g:∀ t:Finset MeanZeroMode,∑ j∈t,w j^2≤D)
    (b:∀ j,‖f j‖≤w j*K):‖X‖^2≤D*K^2:=by
  apply le_of_tendsto' (sq_sum s)
  intro t
  apply (Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ (norm_nonneg _) (b j) 2)).trans
  simp only [mul_pow,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (g t) (by positivity)

end Detector
end Volume
end UV.HeatBulk
