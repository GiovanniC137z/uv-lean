import UV.HeatBulkRotationFrame

/-! A cosine determines its unsigned nonzero frequency by real cell orthonormality. The two signed slots have opposite parities. -/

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

open private negativeMode firstActive_neg firstActive_nonzero from UV.ContinueCurvatureModes
variable (k l:MeanZeroMode)
def forward (k:MeanZeroMode):=0<k.val (firstActive k)
instance (k:MeanZeroMode):Decidable (forward k):=inferInstanceAs (Decidable (0<k.val (firstActive k)))
def head (k:MeanZeroMode):=if forward k then k else mate k

theorem parity:forward (mate k) ↔ ¬forward k:=by
  have a:firstActive (mate k)=firstActive k:=firstActive_neg k
  have t:=firstActive_nonzero k
  unfold forward
  rw [a]
  change 0< -k.val _ ↔ _
  omega
theorem first:forward (head k):=by
  unfold head
  split
  · assumption
  · exact (parity k).mpr (by assumption)
theorem head_read (x:V):shape R (head k) x=√2*Real.cos (turn R x k):=by
  rw [shape_read,if_pos (show 0<(head k).val (firstActive (head k)) from first k)]
  change √2*Real.cos (turn R x (head k))=_
  unfold head
  split
  · rfl
  rw [turn_neg,Real.cos_neg]

include hr in
theorem unique_cos (h:∀ d,Real.cos (turn R d k)=Real.cos (turn R d l)):
    l=k ∨ l=mate k:=by
  have e:shape R (head k)=shape R (head l):=by
    funext x
    rw [head_read,head_read,h]
  have q:=shape_sq hr (head k) (head l)
  rw [e,shape_sq,if_pos rfl,mul_one] at q
  split at q
  next t=>
    unfold head at t
    split_ifs at t with b c
    · exact Or.inl t.symm
    · exact Or.inr (by rw [t,twin])
    · exact Or.inr t.symm
    · exact Or.inl ((mate_injective t).symm)
  rw [mul_zero] at q
  exact False.elim ((vol_pos hr).ne' q)

end Action
end Volume
end UV.HeatBulk
