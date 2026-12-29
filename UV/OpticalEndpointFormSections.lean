import UV.OpticalEndpointFormRellich

/-! Lift finite-occupation maps to radial tests without choosing any uniform particle or photon cutoff. Each test has a common finite set of labels across its radial support. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
variable {I:Type} [DecidableEq I]


variable {V W:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def liftMap (L:V→ₗ[ℂ] W):C V→ₗ[ℂ] C W where
  toFun x:=⟨fun r=>L (x.val r),by
    rcases x with ⟨x,h⟩
    dsimp only
    induction h using Submodule.span_induction with
    | zero=>simp only [Pi.zero_apply,map_zero];exact Submodule.zero_mem _
    | add _ _ _ _ a b=>simp only [Pi.add_apply,map_add];exact Submodule.add_mem _ a b
    | smul c _ _ a=>simp only [Pi.smul_apply,map_smul];exact Submodule.smul_mem _ c a
    | mem x h=>
      obtain ⟨f,v,a,rfl⟩:=h
      simp only [map_smul];exact (tensor a (L v)).property⟩
  map_add' x y:=by apply Subtype.ext;funext r;simp
  map_smul' c x:=by apply Subtype.ext;funext r;simp

abbrev piece (i:I):C (FiniteVec I)→ₗ[ℂ] C ℂ:=liftMap (Finsupp.lapply i)
abbrev place (i:I):C ℂ→ₗ[ℂ] C (FiniteVec I):=liftMap (Finsupp.lsingle i)
abbrev read (d:Chart) (i:I):=(rad d).comp (piece i)
abbrev joint (d:Chart) (I:Type) [DecidableEq I]:=d.lift (embed I)

omit [DecidableEq I] in
theorem read_place (i:I) (x:C ℂ):piece i (place i x)=x:=by
  apply Subtype.ext;funext r
  exact Finsupp.single_eq_same

theorem occupied_set (x:C (FiniteVec I)):
    ∃ s:Finset I,∀ r,(x.val r).support⊆s:=by
  rcases x with ⟨x,h⟩
  dsimp only
  induction h using Submodule.span_induction with
  | zero=>exact ⟨∅,fun _=>by simp⟩
  | mem x h=>
    obtain ⟨f,v,_,rfl⟩:=h
    exact ⟨v.support,fun _=>Finsupp.support_smul⟩
  | add _ _ _ _ a b=>
    obtain ⟨s,v⟩:=a
    obtain ⟨t,w⟩:=b
    exact ⟨s∪t,fun r=>Finsupp.support_add.trans (Finset.union_subset_union (v r) (w r))⟩
  | smul _ _ _ a=>
    obtain ⟨s,v⟩:=a
    exact ⟨s,fun r=>Finsupp.support_smul.trans (v r)⟩

omit [DecidableEq I] in
theorem resolve_test (x:C (FiniteVec I)) (s:Finset I) (p:∀ r,(x.val r).support⊆s):
    x=∑ i∈s,place i (piece i x):=by
  apply Subtype.ext;funext r
  rw [Submodule.coe_sum,Finset.sum_apply]
  change x.val r=∑ i∈s,Finsupp.single i (x.val r i)
  exact (Finsupp.sum_single (x.val r)).symm.trans (Finset.sum_subset (p r)
    (fun i _ a=>by rw [Finsupp.notMem_support_iff.mp a,Finsupp.single_zero]))

theorem finite_sum {q:V→V→ℂ} (a:Pairing q) {J:Type} (g:J→V) (s:Finset J) (x:V):
    q (∑ i∈s,g i) x=∑ i∈s,q (g i) x:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [positive_tests a x]
  | insert i s h b=>rw [Finset.sum_insert h,Finset.sum_insert h,a.add,b]

end Lowest

end UV.WilsonForm
