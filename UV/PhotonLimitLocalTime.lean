import UV.PhotonLimitBoundaryRead

/-! A localized translated probe admits presentations on either side of every sufficiently distant cut. The class includes arbitrary real linear combinations. -/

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
variable (S:Cell)

def Local (f:ℝ→Input):Prop:=∃ d:ℝ,∀ t≥d,∃ A B:Face S,
  (∀ c,A.input false c=f (c-t)) ∧ ∀ c,B.input true c= -f (c+t)

variable {S:Cell} {f g:ℝ→Input}

theorem local_zero (S:Cell):S.Local (fun _=>0):=
  ⟨0,fun _ _=>⟨Face.blank S,Face.blank S,fun _=>rfl,fun _=>by simp [Face.blank]⟩⟩

theorem Local.add (a:S.Local f) (b:S.Local g):S.Local (fun t=>f t+g t):=by
  obtain ⟨d,h⟩:=a
  obtain ⟨e,k⟩:=b
  refine ⟨max d e,?_⟩
  intro t p
  obtain ⟨A,B,l,r⟩:=h t ((le_max_left ..).trans p)
  obtain ⟨C,D,s,u⟩:=k t ((le_max_right ..).trans p)
  exact ⟨A.add C,B.add D,fun c=>by simp [Face.add,l,s],
    fun c=>by simp [Face.add,r,u,add_comm]⟩

theorem Local.smul (a:S.Local f) (r:ℝ):S.Local (fun t=>r • f t):=by
  obtain ⟨d,h⟩:=a
  refine ⟨d,?_⟩
  intro t p
  obtain ⟨A,B,l,v⟩:=h t p
  exact ⟨A.times r,B.times r,fun c=>by simp [Face.times,l],
    fun c=>by simp [Face.times,v]⟩

theorem local_sum {I:Type} (s:Finset I) (f:I→ℝ→Input)
    (h:∀ i,S.Local (f i)):S.Local (fun t=>∑ i∈s,f i t):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using local_zero S
  | insert i s a b=>
    simp only [Finset.sum_insert a]
    exact (h i).add b

end Cell
end UV.PhotonLimit
