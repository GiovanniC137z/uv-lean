import UV.OpticalEndpointFormIsolate

/-! Literal occupation projections act on each test section. Their ranges are specified by the actual number and charge predicates on finite sets of occupied modes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
variable {I:Type} [DecidableEq I]


open scoped Classical
def cut (P:I→Prop):FiniteVec I→ₗ[ℂ] FiniteVec I where
  toFun:=Finsupp.filter P
  map_add' x y:=by ext i;simp only [Finsupp.filter_apply,Finsupp.add_apply];split <;>simp
  map_smul' c x:=by ext i;simp only [Finsupp.filter_apply,RingHom.id_apply,Finsupp.smul_apply];split <;>simp
abbrev keep (P:I→Prop):=liftMap (cut P)
variable (P:I→Prop)
omit [DecidableEq I] in
theorem cut_at (x:FiniteVec I) (i:I):cut P x i=if P i then x i else 0:=Finsupp.filter_apply ..
omit [DecidableEq I] in
theorem keep_at (x:C (FiniteVec I)) (r:ℝ): (keep P x).val r=cut P (x.val r):=rfl

omit [DecidableEq I] in
theorem kept {i:I} (p:P i) (x:C (FiniteVec I)):piece i (keep P x)=piece i x:=by
  apply Subtype.ext;funext r;exact Finsupp.filter_apply_pos P _ p
omit [DecidableEq I] in
theorem lost {i:I} (p:¬P i) (x:C (FiniteVec I)):piece i (keep P x)=0:=by
  apply Subtype.ext;funext r;exact Finsupp.filter_apply_neg P _ p
omit [DecidableEq I] in
theorem keep_twice (x:C (FiniteVec I)):keep P (keep P x)=keep P x:=by
  apply Subtype.ext;funext r;ext i
  simp only [keep_at,cut_at];split <;>rfl
theorem single_kept {i:I} (p:P i) (x:C ℂ):keep P (place i x)=place i x:=by
  apply Subtype.ext;funext r;ext k
  change cut P (Finsupp.single i _) k=Finsupp.single i _ k
  by_cases h:i=k
  · subst k;rw [cut_at,if_pos p]
  simp [cut_at,h]
theorem single_lost {i:I} (p:¬P i) (x:C ℂ):keep P (place i x)=0:=by
  apply Subtype.ext;funext r;ext k
  change cut P (Finsupp.single i _) k=0
  by_cases h:i=k
  · subst k;rw [cut_at,if_neg p]
  simp [cut_at,h]

def Preserves {D:Type} [AddCommGroup D] [Module ℂ D] (T:D→ₗ[ℂ] D) (q:D→D→ℂ):Prop:=
  ∀ x y,q (T x) y=q x (T y)

theorem slots {q:C (FiniteVec I)→C (FiniteVec I)→ℂ} (a:Pairing q)
    (b:∀ i x y,piece i y=0→q (place i x) y=0):Preserves (keep P) q:=by
  intro x y
  obtain ⟨s,u⟩:=occupied_set x
  rw [resolve_test x s u,map_sum,finite_sum a,finite_sum a]
  apply Finset.sum_congr rfl
  intro i _
  by_cases p:P i
  · rw [single_kept P p]
    have k:=b i (piece i x) (y-keep P y) (by rw [map_sub (piece i),kept P p,sub_self])
    rw [←a.swap _ (_-_),a.minus,map_sub,a.swap,a.swap] at k
    exact sub_eq_zero.mp k
  rw [single_lost P p,(positive_tests a _).1,b i _ _ (lost P p y)]

end Lowest

end UV.WilsonForm
