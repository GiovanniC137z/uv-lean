import UV.EditionNode

/-! A direct Catalan majorant for the mass coefficients. The estimate includes
the diagonal by the derivative clause of the Newton recursion. -/
noncomputable section
namespace UV.MassNode
open Real Set Finset

def coef (m : ℝ) (n : ℕ) := (catalan n : ℝ) / (8*m)^n

theorem convolution (m : ℝ) (hm : 0<m) (n : ℕ) :
    (∑ i ∈ range (n+1),coef m i * coef m (n-i)) = coef m (n+1) * (8*m) := by
  have h : catalan (n+1) = ∑ i ∈ range (n+1), catalan i*catalan (n-i) := by
    rw [catalan_succ]
    exact Fin.sum_univ_eq_sum_range (fun i => catalan i*catalan (n-i)) (n+1)
  unfold coef
  rw [h,Nat.cast_sum,pow_succ,div_eq_mul_inv (∑ x ∈ range (n+1), (↑(catalan x * catalan (n - x)):ℝ)), sum_mul,sum_mul]
  apply sum_congr rfl
  intro i hi
  have hil : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.cast_mul,div_mul_div_comm,←pow_add,Nat.add_sub_of_le hil]
  field_simp

theorem equation (P : ℝ) (X : Nodes) (hx : ∀ i, 0<X i) (y : ℝ) (hy : 0<y) (n : ℕ) :
    D (n+2) (F P) X y * (F P y+F P (X 0)) =
      (if n=0 then 1 else 0) -
      ∑ i ∈ range (n+1), D (i+1) (F P) X (X (i+1)) *
        D (n-i+1) (F P) (tail X (i+1)) y := by
  have he := product (regF P) (regF P) (n+2) X hx y hy
  rw [quadratic,sum_range_succ'] at he
  have h : (∑ i ∈ range (n+1), D (i+1) (F P) X (X (i+1)) *
        D (n+2-(i+1)) (F P) (tail X (i+1)) y) =
      ∑ i ∈ range (n+1), D (i+1) (F P) X (X (i+1)) *
        D (n-i+1) (F P) (tail X (i+1)) y := by
    apply sum_congr rfl
    intro i hi
    rw [show n+2-(i+1)=n-i+1 by simp at hi; omega]
  rw [h,Nat.sub_zero,show tail X 0=X from rfl,show D 0 (F P) X (X 0) = F P (X 0) from rfl] at he
  rw [he]; ring

theorem majorant {m : ℝ} (hm : 0<m) (P : ℝ) (n : ℕ) (X : Nodes)
    (hx : ∀ i, 4*m ≤ X i) (y : ℝ) (hy : 4*m ≤ y) :
    |D (n+1) (F P) X y| ≤ coef m n := by
  induction n using Nat.strong_induction_on generalizing X y with
  | h n ih =>
    have hp : ∀ i, 0<X i := fun i => lt_of_lt_of_le (by positivity) (hx i)
    have hpy : 0<y := lt_of_lt_of_le (by positivity) hy
    cases n with
    | zero =>
      have h := first P X y (hp 0) hpy
      simpa [coef,abs_of_nonneg h.1] using h.2
    | succ n =>
      have ha : 8*m ≤ F P y+F P (X 0) := by linarith [lower P y,lower P (X 0), hx 0]
      have ht : 0<8*m := by positivity
      apply le_of_mul_le_mul_right _ ht
      refine (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans ?_
      rw [←abs_of_pos (ht.trans_le ha),←abs_mul,equation P X hp y hpy n,←convolution m hm]
      by_cases e : n=0
      · subst n
        rw [if_pos rfl,sum_range_one,sum_range_one]
        have a := first P X (X 1) (hp 0) (hp 1)
        have b := first P (tail X 1) y (hp 1) hpy
        simp only [Nat.sub_zero, Nat.zero_add,coef,catalan_zero,Nat.cast_one,pow_zero,div_one,one_mul]
        exact abs_le.mpr ⟨by linarith [mul_le_one₀ a.2 b.1 b.2],
          sub_le_self _ (mul_nonneg a.1 b.1)⟩
      rw [if_neg e,zero_sub,abs_neg]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [abs_mul]
      exact mul_le_mul (ih i hi' X hx _ (hx (i+1)))
        (ih (n-i) (by omega) (tail X (i+1)) (fun _ => hx _) y hy)
        (abs_nonneg _) (by unfold coef; positivity)


theorem coef_le {m : ℝ} (hm : 0<m) (n : ℕ) :
    coef m n ≤ 2/((n:ℝ)+1) * (4/(4*m))^n := by
  have h : (n+1)*catalan n ≤ 4^n := by
    rw [succ_mul_catalan_eq_centralBinom,Nat.centralBinom]
    simpa [pow_mul] using Nat.choose_le_two_pow (2*n) n
  have hs : ((n:ℝ)+1)*(catalan n:ℝ) ≤ 4^n := by exact_mod_cast h
  have hb : (4:ℝ)^n ≤ 8^n := by gcongr; norm_num
  rw [show 4/(4*m)=(1:ℝ)/m by field_simp,div_pow,one_pow,coef,mul_pow]
  field_simp
  nlinarith

/-- The bound of display 938, with X 0, ..., X (n-1) followed by X n.
Every evaluation is by iterated Newton slopes, taking derivatives at coincident
nodes. There is no assumption of distinctness or ordering. -/
theorem divided_bound {m : ℝ} (hm : 0<m) (P : ℝ) (n : ℕ) (hn : 1≤n) (X : Nodes)
    (hx : ∀ i, 4*m ≤ X i) :
    |D n (F P) X (X n)| ≤ 2/(n:ℝ) * (4/(4*m))^(n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    simpa using (majorant hm P n X hx _ (hx _)).trans (coef_le hm n)

end UV.MassNode
