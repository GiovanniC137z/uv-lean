import UV.CompleteCarrierLines

/-! The finite-regulator Dirac check, derived from the full diagonal
Clifford relations rather than supplied as a slash-square assumption. -/

noncomputable section

namespace UV

variable {A : Type*} [Ring A] [Algebra ℂ A]

def diagonalCliffordSlash {ι : Type*} [Fintype ι] (γ : ι → A) (p : ι → ℂ) : A :=
  ∑ i, p i • γ i

theorem diagonalCliffordSlash_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → A) (g p : ι → ℂ)
    (hγ : ∀ i j, γ i * γ j + γ j * γ i =
      if i = j then (2 * g i) • (1 : A) else 0) :
    diagonalCliffordSlash γ p * diagonalCliffordSlash γ p =
      (∑ i, g i * p i ^ 2) • (1 : A) := by
  let G := diagonalCliffordSlash γ p
  have he : G * G = ∑ i, ∑ j, (p i * p j) • (γ i * γ j) := by
    dsimp only [G, diagonalCliffordSlash]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hs : (∑ i, ∑ j, (p i * p j) • (γ j * γ i)) = G * G := by
    rw [he, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (p j)]
  have h2 : (2 : ℂ) • (G * G) = (2 : ℂ) • ((∑ i, g i * p i ^ 2) • (1 : A)) := by
    calc
      _ = ∑ i, ∑ j, (p i * p j) • (γ i * γ j + γ j * γ i) := by
        simp only [smul_add, Finset.sum_add_distrib, ← he, hs, two_smul]
      _ = ∑ i, (2 * (g i * p i ^ 2)) • (1 : A) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [hγ, smul_ite, smul_zero, smul_smul]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, if_pos]
        congr 1
        ring
      _ = _ := by rw [← Finset.sum_smul, ← Finset.mul_sum, smul_smul]
  exact (smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0)) h2

theorem diagonalCliffordSlash_mass_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → A) (g p : ι → ℂ) (m : ℂ)
    (hγ : ∀ i j, γ i * γ j + γ j * γ i =
      if i = j then (2 * g i) • (1 : A) else 0) :
    (diagonalCliffordSlash γ p - m • (1 : A)) *
      (diagonalCliffordSlash γ p + m • (1 : A)) =
      ((∑ i, g i * p i ^ 2) - m ^ 2) • (1 : A) := by
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, diagonalCliffordSlash_square γ g p hγ]
  module

def lorentzMetricDiagonal (i : Fin 4) : ℂ := if i = 0 then 1 else -1

theorem lorentzClifford_invariant (p : Fin 4 → ℝ) :
    (∑ i, lorentzMetricDiagonal i * (p i : ℂ) ^ 2) = (feynmanLorentzSquare p : ℂ) := by
  simp [lorentzMetricDiagonal, Fin.sum_univ_succ, feynmanLorentzSquare]
  ring

/-- Equation `Dirac-finite-boundary-check`, for every representation
satisfying the declared Lorentzian Clifford relations. -/
theorem dirac_finite_boundary_check (γ : Fin 4 → A)
    (hγ : ∀ i j, γ i * γ j + γ j * γ i =
      if i = j then (2 * lorentzMetricDiagonal i) • (1 : A) else 0)
    (p : Fin 4 → ℝ) (m η ε : ℝ) :
    let S := diagonalCliffordSlash γ (fun i => (p i : ℂ))
    let D := feynmanLorentzSquare p - m ^ 2
    (S - (m : ℂ) • (1 : A)) *
      (((D : ℂ) + Complex.I * (η * ε : ℝ))⁻¹ • (S + (m : ℂ) • (1 : A))) =
      ((D : ℂ) / ((D : ℂ) + Complex.I * (η * ε : ℝ))) • (1 : A) := by
  dsimp only
  rw [mul_smul_comm, diagonalCliffordSlash_mass_product γ lorentzMetricDiagonal _ (m : ℂ) hγ,
    lorentzClifford_invariant, smul_smul]
  push_cast
  congr 1
  ring

theorem dirac_regulated_scalar_factor_ne_one (D : ℝ) {η ε : ℝ}
    (hη : η ≠ 0) (hε : ε ≠ 0) :
    (D : ℂ) / ((D : ℂ) + Complex.I * (η * ε : ℝ)) ≠ 1 := by
  have hden : (D : ℂ) + Complex.I * (η * ε : ℝ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
      Complex.zero_im] at hi
    exact mul_ne_zero hη hε hi
  intro h
  have he := (div_eq_iff hden).mp h
  have hi := congrArg Complex.im he
  simp at hi
  exact hi.elim hη hε

end UV
