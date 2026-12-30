import UV.ContinueOmegaResultContact

/-! Two internal fields in the literal external-parameter coefficient. Fixed reflection degree also covers a vanishing leading term. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.BareContact
open Polynomial


def form (u a b : ℝ) : Polynomial ℝ := C b+C (2*a)*X+C u*X^2

theorem reflected (u a b : ℝ) (n : ℕ) :
    Polynomial.reflect (2*n) (form u a b ^ n)=form b a u ^ n := by
  have hd : (form u a b).natDegree ≤ 2 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · simp
      · exact (natDegree_C_mul_X_pow_le (2*a) 1 |>.trans (by norm_num : 1≤2)) |>
          (fun h => by simpa using h)
    · exact natDegree_C_mul_X_pow_le _ _
  have he : Polynomial.reflect 2 (form u a b)=form b a u := by
    unfold form
    rw [reflect_add,reflect_add,reflect_C,reflect_C_mul_X_pow,
      show C (2*a)*X=C (2*a)*X^1 by simp,reflect_C_mul_X_pow,
      revAt_le (by decide : 2≤2),revAt_le (by decide : 1≤2)]
    norm_num
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : (form u a b ^n).natDegree ≤ 2*n := by
      rw [natDegree_pow]
      exact (Nat.mul_le_mul_left n hd).trans_eq (Nat.mul_comm _ _)
    rw [pow_succ,pow_succ,Nat.mul_succ,reflect_mul _ _ hm hd,ih,he]

theorem internal (u a b : ℝ) (n : ℕ) :
    let P := form b a u ^ (n+2)
    P.coeff 0=u^(n+2) ∧
    P.coeff 1=2*(n+2:ℝ)*a*u^(n+1) ∧
    P.coeff 2=(n+2:ℝ)*b*u^(n+1)+2*(n+2:ℝ)*(n+1:ℝ)*a^2*u^n := by
  let P := form b a u
  have eq (R : Polynomial ℝ) : R*P=R*C u+R*C (2*a)*X+R*C b*X^2 := by
    simp [P,form,mul_add,mul_assoc]
  induction n with
  | zero =>
    change (P^2).coeff 0=_ ∧ (P^2).coeff 1=_ ∧ (P^2).coeff 2=_
    rw [sq,eq]
    simp [P,form,coeff_mul_X_pow',coeff_mul_C,-map_mul,coeff_C]
    refine ⟨?_,?_,?_⟩ <;> ring
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    change (P^(n+1+2)).coeff 0=_ ∧ (P^(n+1+2)).coeff 1=_ ∧ (P^(n+1+2)).coeff 2=_
    rw [show n+1+2=n+2+1 by omega,pow_succ P (n+2),eq]
    simp only [P]
    simp [coeff_mul_X_pow',coeff_mul_C,-map_mul,h0,h1,h2]
    refine ⟨?_,?_,?_⟩ <;> ring

theorem displayed (u a b : ℝ) {N : ℕ} (hn : 2≤N) :
    (form u a b ^ N).coeff (2*N-2)=
    (N:ℝ)*u^(N-1)*b+2*(N:ℝ)*(N-1:ℝ)*u^(N-2)*a^2 := by
  rw [←revAt_le (by omega : 2≤2*N),← coeff_reflect,reflected]
  obtain ⟨n,rfl⟩ : ∃ n,N=n+2 := ⟨N-2,by omega⟩
  rw [(internal u a b n).2.2,Nat.add_sub_cancel,show n+2-1=n+1 by omega]
  push_cast
  ring

end UV.BareContact
