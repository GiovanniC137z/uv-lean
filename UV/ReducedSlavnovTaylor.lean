import UV.ContinuumNielsenCoefficient

/-! Reduction of the actual canonical bracket by the signed nonminimal
term.  The minimal pairs, antighost pair and multiplier pair are retained
separately, and their weak continuum integrals are evaluated explicitly. -/

noncomputable section
open MeasureTheory

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A] {σ : GradingInvolution A}

theorem nonminimal_product_even (antighostStar B : A)
    (ha : σ.parity antighostStar = antighostStar) (hB : σ.parity B = B) :
    σ.parity (antighostStar * B) = antighostStar * B := by
  rw [map_mul, ha, hB]

theorem nonminimal_product_derivative {p : Bool} (D : GradedDerivative σ p)
    (antighostStar B : A) (hB : D.d B = 0) :
    D.d (antighostStar * B) = D.d antighostStar * B := by
  rw [D.leibniz, hB, mul_zero, add_zero]

theorem canonicalBracketDensity_sub_inert {p : Bool}
    (d : GradedDerivative σ p) (dstar : GradedDerivative σ (!p))
    (R L : A) (hd : d.d L = 0) (ha : dstar.d L = 0) :
    canonicalBracketDensity d dstar (R - L) (R - L) =
      canonicalBracketDensity d dstar R R := by
  simp only [canonicalBracketDensity, rightGradedDerivative, map_sub, hd, ha, sub_zero]

theorem nonminimal_antighost_bracket_density
    (hA : SupercommutativeGrading σ)
    (dbar : GradedDerivative σ true) (dbarStar : GradedDerivative σ false)
    (R L B : A) (hR : σ.parity R = R) (hL : σ.parity L = L)
    (hB : σ.parity B = B) (hdL : dbar.d L = 0)
    (hdaR : dbarStar.d R = 0) (hdaL : dbarStar.d L = B) :
    canonicalBracketDensity dbar dbarStar (R - L) (R - L) =
      B * dbar.d R + B * dbar.d R := by
  have hΓ : σ.parity (R - L) = R - L := by rw [map_sub, hR, hL]
  rw [canonicalBracketDensity_even hA dbar dbarStar hΓ,
    rightGradedDerivative_of_even _ hΓ]
  simp only [koszulSign, ite_true, neg_one_smul, map_sub, hdL, sub_zero,
    hdaR, hdaL, zero_sub, neg_mul_neg]
  have hc := hA.commute false B (by simpa [koszulSign] using hB) (dbar.d R)
  simp only [Bool.false_eq_true, ite_false] at hc
  rw [← hc]

theorem nonminimal_multiplier_bracket_density
    (dB : GradedDerivative σ false) (dBStar : GradedDerivative σ true)
    (R L : A) (haR : dBStar.d R = 0) (haL : dBStar.d L = 0) :
    canonicalBracketDensity dB dBStar (R - L) (R - L) = 0 := by
  simp [canonicalBracketDensity, rightGradedDerivative, haR, haL]

section Continuum

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Algebra ℝ A] [TopologicalSpace A] [SeparatingDual ℝ A]

/-- The full canonical bracket, with all three disjoint sets of pairs. -/
def fullNonminimalBracket (μ : Measure X) (ν : Measure Y) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (dstar : ∀ x, GradedDerivative σ (!(ε x)))
    (dbar : Y → GradedDerivative σ true) (dbarStar : Y → GradedDerivative σ false)
    (dB : Y → GradedDerivative σ false) (dBStar : Y → GradedDerivative σ true)
    (F G : A) : A :=
  continuumCanonicalBracket μ ε d dstar F G +
    weakIntegral ν (fun y => canonicalBracketDensity (dbar y) (dbarStar y) F G) +
    weakIntegral ν (fun y => canonicalBracketDensity (dB y) (dBStar y) F G)

theorem continuum_nonminimal_half_master
    (μ : Measure X) (ν : Measure Y) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (dstar : ∀ x, GradedDerivative σ (!(ε x)))
    (dbar : Y → GradedDerivative σ true) (dbarStar : Y → GradedDerivative σ false)
    (dB : Y → GradedDerivative σ false) (dBStar : Y → GradedDerivative σ true)
    (hA : SupercommutativeGrading σ)
    (R L : A) (B : Y → A) (hR : σ.parity R = R) (hL : σ.parity L = L)
    (hB : ∀ y, σ.parity (B y) = B y)
    (hmin : ∀ x, (d x).d L = 0) (hminStar : ∀ x, (dstar x).d L = 0)
    (hbar : ∀ y, (dbar y).d L = 0)
    (hbarStarR : ∀ y, (dbarStar y).d R = 0)
    (hbarStarL : ∀ y, (dbarStar y).d L = B y)
    (hBStarR : ∀ y, (dBStar y).d R = 0) (hBStarL : ∀ y, (dBStar y).d L = 0)
    (hI : WeakIntegrable ν (fun y => B y * (dbar y).d R)) :
    (1 / 2 : ℚ) • fullNonminimalBracket μ ν ε d dstar dbar dbarStar dB dBStar
      (R - L) (R - L) =
    (1 / 2 : ℚ) • continuumCanonicalBracket μ ε d dstar R R +
      weakIntegral ν (fun y => B y * (dbar y).d R) := by
  have hm : continuumCanonicalBracket μ ε d dstar (R - L) (R - L) =
      continuumCanonicalBracket μ ε d dstar R R := by
    apply weakIntegral_congr
    intro x
    exact canonicalBracketDensity_sub_inert (d x) (dstar x) R L (hmin x) (hminStar x)
  have hb : (fun y => canonicalBracketDensity (dbar y) (dbarStar y) (R - L) (R - L)) =
      fun y => B y * (dbar y).d R + B y * (dbar y).d R := by
    funext y
    exact nonminimal_antighost_bracket_density hA (dbar y) (dbarStar y)
      R L (B y) hR hL (hB y) (hbar y) (hbarStarR y) (hbarStarL y)
  have hz : (fun y => canonicalBracketDensity (dB y) (dBStar y) (R - L) (R - L)) =
      fun _ => (0 : A) := by
    funext y
    exact nonminimal_multiplier_bracket_density (dB y) (dBStar y) R L (hBStarR y) (hBStarL y)
  rw [fullNonminimalBracket, hm, hb, hz, weakIntegral_zero, add_zero,
    weakIntegral_add hI hI, ← two_smul ℚ, smul_add, smul_smul]
  norm_num

/-- The linear nonminimal integral has exactly its declared antifield
variation when the canonical distributional kernel evaluates the field.
This is the coordinate rule used above, derived on the weak integral. -/
theorem nonminimal_integral_antifield_derivative
    (ν : Measure Y) (D : GradedDerivative σ false)
    (LD : A →L[ℝ] A) (hLD : ∀ f, LD f = D.d f)
    (antighostStar B : Y → A) (Bvalue : A)
    (hDB : ∀ y, D.d (B y) = 0)
    (hI : WeakIntegrable ν (fun y => antighostStar y * B y))
    (hcoordinate : weakIntegral ν (fun y => D.d (antighostStar y) * B y) = Bvalue) :
    D.d (weakIntegral ν (fun y => antighostStar y * B y)) = Bvalue := by
  rw [weakIntegral_gradedDerivative ν D LD hLD hI]
  have hpoint : (fun y => D.d (antighostStar y * B y)) =
      fun y => D.d (antighostStar y) * B y := by
    funext y
    rw [D.leibniz, hDB, mul_zero, add_zero]
  rw [hpoint, hcoordinate]

end Continuum

end UV
