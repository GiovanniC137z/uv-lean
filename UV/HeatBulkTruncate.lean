import UV.HeatBulkBulkTail

/-! Canonical Hilbert space coordinates and their finite restrictions. All finite tests are dense and their readouts are the original Gaussian cylinders. -/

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

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

open PhotonLimit
open scoped Classical
variable (u:Input)

def trunc (t:Finset Key) (v:Sample):Input:=∑ i∈t,lp.single 2 i (v i)

theorem trunc_limit (v:Input):Tendsto (fun t=>trunc t v) atTop (𝓝 v):=
  lp.hasSum_single (by norm_num) v

variable (t:Finset Key) (v:Sample)
theorem trunc_val (i:Key):trunc t v i=if i∈t then v i else 0:=by
  simp [trunc,Finset.sum_apply,Pi.single_apply]

theorem clip_iso:isonormal normalized_law (trunc t v)=∑ i∈t,summand normalized_law v i:=by
  unfold isonormal
  rw [tsum_eq_sum (s:=t)]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [summand,trunc_val,hi,if_true]
  intro i hi
  apply Lp.ext
  have a:(summand normalized_law (trunc t v) i:Sample→ℝ)=ᵐ[commonGaussian 4]
      fun x=>trunc t v i*standardized x i:=MemLp.coeFn_toLp _
  refine a.trans ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (commonGaussian 4)] with x hx
  rw [trunc_val,if_neg hi,zero_mul,hx];rfl

theorem trunc_norm:‖trunc t v‖^2=SlabPhoton.cost t v:=by
  have h:=isonormal_sq normalized_law _ (slot_sum (trunc t v)).summable
  rw [(slot_sum (trunc t v)).tsum_eq,clip_iso,partial_sq] at h
  exact h.symm

theorem clip_read:observed hr ha m e (trunc t v)=
    variance (commonGaussian 4) (exactWeight hr ha e m) (reading t v):=by
  rw [observed,clip_iso]
  exact variance_ae _ (partial_ae normalized_law v t)

end Volume
end UV.HeatBulk
