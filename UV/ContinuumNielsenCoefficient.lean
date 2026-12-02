import UV.NielsenCoefficient
import UV.ContinuumBVAction

/-! The Nielsen coefficient calculation with a genuine weak continuum
antibracket.  Pointwise derivative densities, their common domain and their
integrability are retained; no finite field-index truncation is made. -/

noncomputable section
open MeasureTheory

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A] {σ : GradingInvolution A}

def canonicalBracketDensity {p : Bool}
    (d : GradedDerivative σ p) (dstar : GradedDerivative σ (!p)) (F G : A) : A :=
  rightGradedDerivative d F * dstar.d G - rightGradedDerivative dstar F * d.d G

theorem canonicalBracketDensity_even
    (hA : SupercommutativeGrading σ) {p : Bool}
    (d : GradedDerivative σ p) (dstar : GradedDerivative σ (!p))
    {F : A} (hF : σ.parity F = F) :
    canonicalBracketDensity d dstar F F =
      rightGradedDerivative d F * dstar.d F + rightGradedDerivative d F * dstar.d F := by
  have hd := gradedDerivative_homogeneous_value (p := false) d
    (by simpa [koszulSign] using hF)
  have ha := gradedDerivative_homogeneous_value (p := false) dstar
    (by simpa [koszulSign] using hF)
  simp only [canonicalBracketDensity, rightGradedDerivative_of_even _ hF]
  cases p
  · simp [koszulSign] at hd ha ⊢
    have hc := hA.commute false (d.d F) (by simpa [koszulSign] using hd) (dstar.d F)
    simp only [Bool.false_eq_true, ite_false] at hc
    rw [hc]
  · simp [koszulSign] at hd ha ⊢
    have hc := hA.commute false (dstar.d F) (by simpa [koszulSign] using ha) (d.d F)
    simp only [Bool.false_eq_true, ite_false] at hc
    rw [hc]
    abel

theorem odd_derivative_canonical_master_density
    (hA : SupercommutativeGrading σ) {p : Bool}
    (D : GradedDerivative σ true)
    (d : GradedDerivative σ p) (dstar : GradedDerivative σ (!p))
    (hcomm : ∀ x, D.d (d.d x) = koszulSign p • d.d (D.d x))
    (hcommstar : ∀ x, D.d (dstar.d x) = koszulSign (!p) • dstar.d (D.d x))
    {Γ : A} (hΓ : σ.parity Γ = Γ) :
    D.d (rightGradedDerivative d Γ * dstar.d Γ) =
      -canonicalBracketDensity d dstar Γ (D.d Γ) := by
  simp only [canonicalBracketDensity, rightGradedDerivative_of_even _ hΓ]
  rw [smul_mul_assoc, map_smul, D.leibniz]
  have hd := gradedDerivative_homogeneous_value (p := false) d
    (by simpa [koszulSign] using hΓ)
  have ha := gradedDerivative_homogeneous_value (p := false) dstar
    (by simpa [koszulSign] using hΓ)
  have hDG := gradedDerivative_homogeneous_value (p := false) D
    (by simpa [koszulSign] using hΓ)
  have hDF := gradedDerivative_homogeneous_value (p := true) d
    (by simpa [koszulSign] using hDG)
  rw [hcomm, hcommstar]
  cases p
  · simp [koszulSign] at hd ha hDF ⊢
    rw [hd]
    have hc := hA.commute true (d.d (D.d Γ)) (by simpa [koszulSign] using hDF) (dstar.d Γ)
    simp only [ite_true, ha, neg_mul] at hc
    rw [hc]
  · simp [koszulSign] at hd ha hDF ⊢
    rw [hd]
    have hc := hA.commute false (dstar.d Γ) (by simpa [koszulSign] using ha) (d.d (D.d Γ))
    simp only [Bool.false_eq_true, ite_false] at hc
    rw [hc]
    noncomm_ring

section Continuum

variable {X : Type*} [MeasurableSpace X]
  [Algebra ℝ A] [TopologicalSpace A] [SeparatingDual ℝ A]

def continuumCanonicalBracket (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (dstar : ∀ x, GradedDerivative σ (!(ε x))) (F G : A) : A :=
  weakIntegral μ (fun x => canonicalBracketDensity (d x) (dstar x) F G)

theorem continuum_canonical_half_master
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (dstar : ∀ x, GradedDerivative σ (!(ε x)))
    (hA : SupercommutativeGrading σ) {Γ : A} (hΓ : σ.parity Γ = Γ)
    (hI : WeakIntegrable μ (fun x => rightGradedDerivative (d x) Γ * (dstar x).d Γ)) :
    (1 / 2 : ℚ) • continuumCanonicalBracket μ ε d dstar Γ Γ =
      weakIntegral μ (fun x => rightGradedDerivative (d x) Γ * (dstar x).d Γ) := by
  have he : (fun x => canonicalBracketDensity (d x) (dstar x) Γ Γ) =
      fun x => rightGradedDerivative (d x) Γ * (dstar x).d Γ +
        rightGradedDerivative (d x) Γ * (dstar x).d Γ := by
    funext x
    exact canonicalBracketDensity_even hA (d x) (dstar x) hΓ
  rw [continuumCanonicalBracket, he, weakIntegral_add hI hI, ← two_smul ℚ, smul_smul]
  norm_num

theorem continuum_odd_derivative_canonical_master
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (dstar : ∀ x, GradedDerivative σ (!(ε x)))
    (hA : SupercommutativeGrading σ) (D : GradedDerivative σ true)
    (LD : A →L[ℝ] A) (hLD : ∀ f, LD f = D.d f)
    (hcomm : ∀ x f, D.d ((d x).d f) = koszulSign (ε x) • (d x).d (D.d f))
    (hcommstar : ∀ x f, D.d ((dstar x).d f) =
      koszulSign (!(ε x)) • (dstar x).d (D.d f))
    {Γ : A} (hΓ : σ.parity Γ = Γ)
    (hI : WeakIntegrable μ (fun x => rightGradedDerivative (d x) Γ * (dstar x).d Γ))
    (hInsertion : WeakIntegrable μ (fun x => canonicalBracketDensity (d x) (dstar x) Γ (D.d Γ))) :
    D.d ((1 / 2 : ℚ) • continuumCanonicalBracket μ ε d dstar Γ Γ) =
      -continuumCanonicalBracket μ ε d dstar Γ (D.d Γ) := by
  rw [continuum_canonical_half_master μ ε d dstar hA hΓ hI,
    weakIntegral_gradedDerivative μ D LD hLD hI]
  have he : (fun x => D.d (rightGradedDerivative (d x) Γ * (dstar x).d Γ)) =
      fun x => -canonicalBracketDensity (d x) (dstar x) Γ (D.d Γ) := by
    funext x
    exact odd_derivative_canonical_master_density hA D (d x) (dstar x)
      (hcomm x) (hcommstar x) hΓ
  rw [he, weakIntegral_neg hInsertion]
  rfl

/-- The complete weak-continuum Nielsen identity, on the exact common
domain admitting the extended master identity and its insertion. -/
theorem continuum_nielsen_from_extended_ST
    {B : Type*} [Ring B] [Algebra ℚ B]
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (dstar : ∀ x, GradedDerivative σ (!(ε x)))
    (hA : SupercommutativeGrading σ) (D : GradedDerivative σ true)
    (LD : A →L[ℝ] A) (hLD : ∀ f, LD f = D.d f)
    (hcomm : ∀ x f, D.d ((d x).d f) = koszulSign (ε x) • (d x).d (D.d f))
    (hcommstar : ∀ x f, D.d ((dstar x).d f) =
      koszulSign (!(ε x)) • (dstar x).d (D.d f))
    (atZero : A →ₐ[ℚ] B) (Γ χ dζΓ : A)
    (hΓ : σ.parity Γ = Γ) (hχ : σ.parity χ = -χ)
    (hcoordinate : D.d χ = 1) (hzero : atZero χ = 0)
    (hI : WeakIntegrable μ (fun x => rightGradedDerivative (d x) Γ * (dstar x).d Γ))
    (hInsertion : WeakIntegrable μ (fun x => canonicalBracketDensity (d x) (dstar x) Γ (D.d Γ)))
    (hextended : (1 / 2 : ℚ) • continuumCanonicalBracket μ ε d dstar Γ Γ + χ * dζΓ = 0) :
    atZero dζΓ = atZero (continuumCanonicalBracket μ ε d dstar Γ (D.d Γ)) := by
  have h := congrArg (fun f => atZero (D.d f)) hextended
  dsimp only at h
  rw [map_add, continuum_odd_derivative_canonical_master μ ε d dstar hA D LD hLD
    hcomm hcommstar hΓ hI hInsertion, D.leibniz, hcoordinate, if_pos rfl, hχ, one_mul,
    map_zero, map_zero, map_add, map_neg, map_add, map_mul, map_neg, hzero,
    neg_zero, zero_mul, add_zero] at h
  exact (neg_add_eq_zero.mp h).symm

end Continuum

end UV
