import UV.ZeroBorderTaylor

/-! Triangular division of the two real Taylor jets. The denominator
at order zero suffices. All products remain finite at every order. -/

noncomputable section
open Matrix Polynomial
open scoped ContDiff
namespace UV.CellSpectrum

def realJet (f : ℝ → ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n+1), monomial k (response f k)

theorem matches_realJet {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    Matches n f (realJet f n) := by
  refine ⟨hf,fun k hk => ?_⟩
  simp [realJet,Polynomial.finset_sum_coeff,coeff_monomial,Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

theorem matches_mul {f g : ℝ → ℂ} {p q : ℂ[X]} {n : ℕ} (hf : Matches n f p)
    (hg : Matches n g q) : response (fun t => f t*g t) n = (p*q).coeff n := by
  have hd := determinant_response (fun t => !![f t,0;0,g t]) !![p,0;0,q] n (by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hf
    · simpa only [map_zero] using matches_const 0 n
    · simpa only [map_zero] using matches_const 0 n
    · exact hg)
  simpa [Matrix.det_fin_two] using hd

theorem charge_product {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    response (fun t => f t*g t) n =
      ∑ i ∈ Finset.range (n+1), response f i * response g (n-i) := by
  rw [matches_mul (matches_realJet hf n) (matches_realJet hg n),coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f:=fun i j =>
      (realJet f n).coeff i * (realJet g n).coeff j)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(matches_realJet hf n).2 _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
    (matches_realJet hg n).2 _ (Nat.sub_le _ _)]

def divideSeries (A B : ℕ → ℂ) (n : ℕ) : ℂ :=
  (A n - ∑ i : Fin n, divideSeries A B i.val * B (n-i.val)) / B 0
termination_by n

theorem charge_division {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hn : g 0 ≠ 0) (n : ℕ) :
    response f n = divideSeries (response (fun t => f t*g t)) (response g) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [divideSeries,charge_product hf hg,Finset.sum_range_succ,Nat.sub_self]
    have hs : ∑ i : Fin n, divideSeries (response (fun t => f t*g t)) (response g) i.val *
        response g (n-i.val) = ∑ i ∈ Finset.range n, response f i * response g (n-i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => response f i * response g (n-i)) n]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * response g (n-i.val)) (ih i.val i.isLt).symm
    rw [hs,add_sub_cancel_left,mul_div_cancel_right₀ _ (by simpa [response] using hn)]

end UV.CellSpectrum