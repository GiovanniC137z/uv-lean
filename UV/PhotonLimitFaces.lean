import UV.PhotonLimitFirstLimit

/-! Explicit half-space witnesses. Finite real spatial packets and finite linear combinations can share one cut. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell


def Paired (S:Cell) (x y:Input):Prop:=∃ A:Face S,A.input false 0=x ∧ A.input true 0=y

namespace Paired
variable {S:Cell} {x y u v:Input}

theorem zero (S:Cell):S.Paired 0 0:=⟨Face.blank S,rfl,rfl⟩

theorem add (h:S.Paired x y) (b:S.Paired u v):S.Paired (x+u) (y+v):=by
  obtain ⟨A,rfl,rfl⟩:=h
  obtain ⟨B,rfl,rfl⟩:=b
  exact ⟨A.add B,rfl,rfl⟩

theorem smul (h:S.Paired x y) (c:ℝ):S.Paired (c • x) (c • y):=by
  obtain ⟨A,rfl,rfl⟩:=h
  exact ⟨A.times c,rfl,rfl⟩

theorem sum {I:Type} (s:Finset I) (f g:I→Input) (b:∀ i,S.Paired (f i) (g i)):
    S.Paired (∑ i∈s,f i) (∑ i∈s,g i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using zero S
  | insert i s h t=>rw [Finset.sum_insert h,Finset.sum_insert h];exact (b i).add t

theorem read (S:Cell) (k:Mode) (l:Ray) (t:ℝ) (a:0≤t):
    S.Paired (S.tap k l (-t)) (S.tap k l t):=by
  exact ⟨S.detector k l t a,by simp [detector,loc],by simp [detector,loc]⟩
end Paired


end Cell
end UV.PhotonLimit
