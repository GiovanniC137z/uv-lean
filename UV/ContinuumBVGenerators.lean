import UV.ContinuumClassicalBV

/-! Canonical Hamiltonian evaluation on actual smeared continuum fields
and antifields.  The coordinate input is the smeared canonical variation
rule, and the signed BRST action is the conclusion. -/

noncomputable section
open MeasureTheory

namespace UV

variable {X A : Type*} [MeasurableSpace X] [Ring A] [Algebra ℚ A] [Algebra ℝ A]
  [TopologicalSpace A] [SeparatingDual ℝ A] {σ : GradingInvolution A}

theorem continuum_canonical_hamiltonian_on_field
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (da : ∀ x, GradedDerivative σ (!(ε x)))
    (Γ : A) (hΓ : σ.parity Γ = Γ) (s : GradedDerivative σ true)
    (Ls : A →L[ℝ] A) (hLs : ∀ F, Ls F = s.d F)
    (φ : X → A) (test : X → ℝ)
    (hI : WeakIntegrable μ (fun x => test x • φ x))
    (hfield : ∀ x, (d x).d (weakIntegral μ (fun y => test y • φ y)) = test x • (1 : A))
    (hfieldAf : ∀ x, (da x).d (weakIntegral μ (fun y => test y • φ y)) = 0)
    (haf : ∀ x, (da x).d Γ = koszulSign (ε x) • s.d (φ x)) :
    continuumCanonicalBracket μ ε d da Γ (weakIntegral μ (fun x => test x • φ x)) =
      s.d (weakIntegral μ (fun x => test x • φ x)) := by
  have he (x) : canonicalBracketDensity (d x) (da x) Γ
      (weakIntegral μ (fun y => test y • φ y)) = test x • s.d (φ x) := by
    rw [canonicalBracketDensity, hfieldAf, mul_zero, hfield,
      rightGradedDerivative_of_even _ hΓ, haf, koszulSign_not, neg_smul,
      smul_smul, koszulSign_square, one_smul, neg_mul, zero_sub, neg_neg,
      mul_smul_comm, mul_one]
  rw [continuumCanonicalBracket]
  simp_rw [he]
  calc
    weakIntegral μ (fun x => test x • s.d (φ x)) =
        weakIntegral μ (fun x => Ls (test x • φ x)) := by
      apply weakIntegral_congr
      intro x
      rw [map_smul, hLs]
    _ = Ls (weakIntegral μ (fun x => test x • φ x)) := weakIntegral_map Ls hI
    _ = _ := hLs _

omit [SeparatingDual ℝ A] in
theorem continuum_canonical_hamiltonian_on_antifield
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (da : ∀ x, GradedDerivative σ (!(ε x)))
    (Γ : A) (hΓ : σ.parity Γ = Γ) (antifield : X → A) (test : X → ℝ)
    (hfield : ∀ x, (d x).d (weakIntegral μ (fun y => test y • antifield y)) = 0)
    (hfieldAf : ∀ x, (da x).d (weakIntegral μ (fun y => test y • antifield y)) = test x • (1 : A)) :
    continuumCanonicalBracket μ ε d da Γ (weakIntegral μ (fun x => test x • antifield x)) =
      weakIntegral μ (fun x => test x • (koszulSign (ε x) • (d x).d Γ)) := by
  apply weakIntegral_congr
  intro x
  rw [canonicalBracketDensity, hfield, mul_zero, sub_zero, hfieldAf,
    rightGradedDerivative_of_even _ hΓ, mul_smul_comm, mul_one]

end UV
