import UV.OpticalEndpointFormFibre

/-! Boundedness on a compact set is preserved by finite radial superpositions. The stronger column estimate only needs one superposition. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}


variable {n:Form V}
theorem right_budget (h:Fibre n) (K:Set ℝ) (k:IsCompact K) {g:V→ℝ}
    (c:∀ y:V,∃ A:ℝ,0≤A ∧ ∀ x:V,∀ r∈K,‖n r x y‖≤A*g x)
    (y:C V) : ∃ A:ℝ,0≤A ∧ ∀ x:V,∀ r∈K,‖n r x (y.val r)‖≤A*g x:=by
  rcases y with ⟨y,hy⟩
  dsimp only
  induction hy using Submodule.span_induction with
  | mem y t=>
    obtain ⟨f,v,hf,rfl⟩:=t
    obtain ⟨A,a,d⟩:=c v
    obtain ⟨B,b⟩:=k.exists_bound_of_continuousOn hf.1.continuous.continuousOn
    refine ⟨max 0 B*A,by positivity,fun x r hr=>?_⟩
    rw [(h.pair r).right_smul,norm_mul,mul_assoc]
    exact mul_le_mul ((b r hr).trans (le_max_right ..)) (d x r hr) (norm_nonneg _) (le_max_left ..)
  | zero=>
    refine ⟨0,le_rfl,fun x r _=>?_⟩
    rw [Pi.zero_apply,(positive_tests (h.pair r) x).2,norm_zero,zero_mul]
  | add _ _ _ _ e f=>
    obtain ⟨A,a,l⟩:=e
    obtain ⟨B,b,m⟩:=f
    refine ⟨A+B,by positivity,fun x r hr=>?_⟩
    rw [Pi.add_apply,(h.pair r).right_add,add_mul]
    exact (norm_add_le ..).trans (add_le_add (l x r hr) (m x r hr))
  | smul t _ _ e=>
    obtain ⟨A,a,l⟩:=e
    refine ⟨‖t‖*A,by positivity,fun x r hr=>?_⟩
    rw [Pi.smul_apply,(h.pair r).right_smul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (l x r hr) (norm_nonneg _)

theorem test_budget (h:Fibre n) (x y:C V) (K:Set ℝ) (k:IsCompact K) (u:K⊆interval):
    ∃ A:ℝ,∀ r∈K,‖n r (x.val r) (y.val r)‖≤A:=by
  have t:∀ v:V,∃ A:ℝ,∀ r∈K,‖n r v (y.val r)‖≤A:=by
    intro v
    rcases y with ⟨y,hy⟩
    dsimp only
    induction hy using Submodule.span_induction with
    | mem y p=>
      obtain ⟨f,w,hf,rfl⟩:=p
      obtain ⟨A,d⟩:=h.local_bound v w K k u
      obtain ⟨B,b⟩:=k.exists_bound_of_continuousOn hf.1.continuous.continuousOn
      refine ⟨max 0 B*A,fun r hr=>?_⟩
      rw [(h.pair r).right_smul,norm_mul]
      exact mul_le_mul ((b r hr).trans (le_max_right ..)) (d r hr) (norm_nonneg _) (le_max_left ..)
    | zero=>exact ⟨0,fun r _=>by rw [Pi.zero_apply,(positive_tests (h.pair r) v).2,norm_zero]⟩
    | add _ _ _ _ a b=>
      obtain ⟨A,l⟩:=a;obtain ⟨B,m⟩:=b
      exact ⟨A+B,fun r hr=>by rw [Pi.add_apply,(h.pair r).right_add];exact (norm_add_le ..).trans (add_le_add (l r hr) (m r hr))⟩
    | smul a _ _ b=>
      obtain ⟨B,m⟩:=b
      exact ⟨‖a‖*B,fun r hr=>by rw [Pi.smul_apply,(h.pair r).right_smul,norm_mul];exact mul_le_mul_of_nonneg_left (m r hr) (norm_nonneg _)⟩
  rcases x with ⟨x,hx⟩
  dsimp only
  induction hx using Submodule.span_induction with
  | mem x p=>
    obtain ⟨f,w,hf,rfl⟩:=p
    obtain ⟨A,d⟩:=t w
    obtain ⟨B,b⟩:=k.exists_bound_of_continuousOn hf.1.continuous.continuousOn
    refine ⟨max 0 B*A,fun r hr=>?_⟩
    rw [(h.pair r).scale,norm_mul,Complex.norm_conj]
    exact mul_le_mul ((b r hr).trans (le_max_right ..)) (d r hr) (norm_nonneg _) (le_max_left ..)
  | zero=>exact ⟨0,fun r _=>by rw [Pi.zero_apply,(positive_tests (h.pair r) _).1,norm_zero]⟩
  | add _ _ _ _ a b=>
    obtain ⟨A,l⟩:=a;obtain ⟨B,m⟩:=b
    refine ⟨A+B,fun r hr=>?_⟩
    rw [Pi.add_apply,(h.pair r).add]
    exact (norm_add_le ..).trans (add_le_add (l r hr) (m r hr))
  | smul a _ _ b=>
    obtain ⟨B,m⟩:=b
    refine ⟨‖a‖*B,fun r hr=>?_⟩
    rw [Pi.smul_apply,(h.pair r).scale,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (m r hr) (norm_nonneg _)

end UV.WilsonForm
