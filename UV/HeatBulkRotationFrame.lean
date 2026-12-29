import UV.HeatBulkRotationMode

/-! Paired Fourier cutoffs exhaust all modes. Inversion and genuine four-position translations act on the same transverse periodic field. -/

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
open scoped Classical
namespace Action
variable (A:Action)
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

def both (s:Finset MeanZeroMode):=s∪s.image mate
theorem full:Tendsto both atTop atTop:=by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop s] with t h
  exact h.trans (Finset.subset_union_left)
theorem return_mode (s:Finset MeanZeroMode) (k:MeanZeroMode) (b:k∈both s):
    mate k∈both s:=by
  rcases Finset.mem_union.mp b with h|h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  obtain ⟨l,g,rfl⟩:=Finset.mem_image.mp h
  rw [twin]
  exact Finset.mem_union_left _ g
theorem switch (s:Finset MeanZeroMode) (f:MeanZeroMode→V):
    ∑ k∈both s,f (mate k)=∑ k∈both s,f k:=
  Finset.sum_bij' (fun k _=>mate k) (fun k _=>mate k)
    (return_mode s) (return_mode s) (fun _ _=>twin _) (fun _ _=>twin _) (fun _ _=>rfl)

theorem dual_field (X:Sample) (s:Finset MeanZeroMode) (x:V):
    (truncated hr a (both s) (A.act X)).A x=
      ∑ k∈both s,(shape R k x*A.c k+shape R (mate k) x*A.s (mate k)) • block hr a X k:=by
  rw [truncated_read]
  simp only [block_act,smul_add,smul_smul,add_smul,Finset.sum_add_distrib]
  rw [←switch s (fun k=> (shape R k x*A.s k) • block hr a X (mate k))]
  simp only [twin]

theorem turn_neg (R:ℝ) (d:V) (k:MeanZeroMode):turn R d (mate k)= -turn R d k:=
  reverse_phase k _

def slide (R:ℝ) (d:V):Action where
  c k:=Real.cos (turn R d k)
  s k:=Real.sin (turn R d k)
  unit k:=Real.cos_sq_add_sin_sq _
  same k:=by rw [turn_neg,Real.sin_neg,neg_sq]
  dual k:=by rw [turn_neg,Real.sin_neg,Real.cos_neg];ring
  right k:=by rw [turn_neg,Real.sin_neg,Real.cos_neg];ring

def invert:Action where
  c k:=if 0<k.val (firstActive k) then -1 else 1
  s _:=0
  unit k:=by split <;> norm_num
  same _:=rfl
  dual _:=by simp
  right _:=by simp

end Action
end Volume
end UV.HeatBulk
