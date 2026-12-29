import UV.HeatBulkWire

/-! Orthogonal actions on the signed real Fourier modes, with their duals and finite invariant panels. -/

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

theorem twin (k:MeanZeroMode):mate (mate k)=k:=by apply Subtype.ext;simp [mate]
theorem apart (k:MeanZeroMode):mate k≠k:=by
  intro h
  apply k.property
  funext i
  have a:=congrFun (congrArg Subtype.val h) i
  change -k.val i=k.val i at a
  change k.val i=0
  omega
def flip (i:Key):Key:=(mate i.1,i.2)
theorem twice (i:Key):flip (flip i)=i:=by simp [flip,twin]
def span (s:Finset Key):=s∪s.image flip
theorem stays {s:Finset Key} {i:Key}:i∈span s↔flip i∈span s:=by
  suffices ∀ j∈span s,flip j∈span s from
    ⟨fun h=>this i h,fun h=>twice i ▸ this _ h⟩
  intro j h
  rcases Finset.mem_union.mp h with h|h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp h
  rw [twice]
  exact Finset.mem_union_left _ hl

theorem perm {E:Type} [AddCommMonoid E] (s:Finset Key) (f:Key→E):
    ∑ i∈span s,f (flip i)=∑ i∈span s,f i:=
  Finset.sum_bij' (fun i _=>flip i) (fun i _=>flip i)
    (fun _ h=>stays.mp h) (fun _ h=>stays.mp h) (fun _ _=>twice _) (fun _ _=>twice _)
    (fun _ _=>rfl)

end Action
structure Action where
  c:MeanZeroMode→ℝ
  s:MeanZeroMode→ℝ
  unit:∀ k,c k^2+s k^2=1
  same:∀ k,s (mate k)^2=s k^2
  dual:∀ k,c k*s k+s (mate k)*c (mate k)=0
  right:∀ k,c k*s (mate k)+s k*c (mate k)=0
namespace Action
variable (A:Action)
def adj : Action where
  c:=A.c
  s k:=A.s (mate k)
  unit k:=by rw [A.same,A.unit]
  same k:=A.same _
  dual k:=by rw [twin,A.right]
  right k:=by rw [twin,A.dual]
def act (X:Sample) (i:Key):=A.c i.1*X i+A.s i.1*X (flip i)
theorem meas:Measurable A.act:=by unfold act;fun_prop

theorem inverse (X:Sample):A.adj.act (A.act X)=X:=by
  funext i
  simp only [act,adj,twice,show (flip i).1=mate i.1 from rfl]
  linear_combination X i * A.unit i.1 + X i * A.same i.1 + X (flip i) * A.dual i.1

end Action
end Volume
end UV.HeatBulk
