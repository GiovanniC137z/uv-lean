import UV.MagneticConversionClusterTable

/-! Uniform clustering by comparison with the exactly independent law, and multilinearity in deterministic envelopes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {I:Type} [LinearOrder I] [Fintype I]
variable {α:Type} {f:I→α→Sample ι→ℂ}

omit [Fintype I] in
theorem connected_scale (c:I→ℂ) (M:Table I) (s:Finset I):
    connected (fun t=>(∏ i∈t,c i)*M t) s=(∏ i∈s,c i)*connected M s:=by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases n:s.Nonempty
    · rw [cumulant _ n,cumulant M n,mul_sub,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have u:=smaller ht
      rw [ih t u]
      calc
        _ = ((∏ i∈s\t,c i)*∏ i∈t,c i)*(connected M t*M (s\t)):=by ring
        _ = _:=by rw [Finset.prod_sdiff u.1]
    rw [connected,dif_neg n,connected,dif_neg n,mul_zero]

theorem linked_scale (c:I→ℂ) (A:Cov ι) (g:I→Sample ι→ℂ):
    linked A (fun i x=>c i*g i x)=(∏ i,c i)*linked A g:=by
  have h:moment A (fun i x=>c i*g i x)=
      (fun t=>(∏ i∈t,c i)*moment A g t):=by
    ext1 t
    simp only [moment,Finset.prod_mul_distrib,integral_const_mul]
  unfold linked
  rw [h,connected_scale]

theorem clustering (owner:ι→I) (h:∀ i,Tame (f i))
    (r:∀ x,respects owner (fun i=>f i x)):
    ∃ K:ℝ,0≤K ∧ ∀ x A,Corr A→‖linked A (fun i=>f i x)‖≤K ∧
      ∀ p:I→Bool,Mixed p Finset.univ→∀ ε:ℝ,0≤ε→
      (∀ i j,p (owner i)≠p (owner j)→|A i j|≤ε^2)→
        ‖linked A (fun i=>f i x)‖≤K*ε:=by
  obtain ⟨K,a,t⟩:=linked_stability h
  refine ⟨K,a,fun x A g=>⟨(t x A g).1,fun p l ε q u=>?_⟩⟩
  have c:=g.cut (p ∘ owner)
  have v:linked (cut (p ∘ owner) A) (fun i=>f i x)=0:=
    vanish (moment_empty _ _) (factor_cut g owner (fun i=>(h i).1 x) (r x) p) l
  have w:∀ i j,|A i j-cut (p ∘ owner) A i j|≤ε^2:=by
    intro i j
    rw [cut_entry,Function.comp_apply,Function.comp_apply]
    split_ifs with e
    · simpa using sq_nonneg ε
    · simpa using u i j e
  simpa only [v,sub_zero] using (t x A g).2 _ c ε q w


end Cluster
end UV.Conversion
