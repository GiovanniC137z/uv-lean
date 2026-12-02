import UV.CarrierStructure
import Mathlib.Analysis.CStarAlgebra.Basic

/-! Directed and central scalar lines in the actual two-character model of
the quotient carrier, together with its comparison adjoint and finite
regulated resolvents. The existing quotient equivalence supplies the
literal polynomial-quotient interpretation. Distributional boundary limits
are not claimed by the finite-regulator identities. -/

noncomputable section
open scoped ComplexConjugate

namespace UV.Carrier

/-- The directed scalar embedding is a real-algebra map; its two complex
characters are the scalar and its complex conjugate. -/
def directedEmbedding : ℂ →ₐ[ℝ] Algebra where
  toFun z := (z, conj z)
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp
  commutes' r := by
    apply Prod.ext <;> simp

def carrierScalar (z : ℂ) : Algebra := (z, z)

def carrierEven (z : Algebra) : ℂ := (z.1 + z.2) / 2

def carrierOdd (z : Algebra) : ℂ := (z.1 - z.2) / 2

def coefficientAdjoint (z : Algebra) : Algebra := (conj z.1, conj z.2)

def carrierParity (z : Algebra) : Algebra := (z.2, z.1)

def carrierFunction (F : ℂ → ℂ) (z : Algebra) : Algebra := (F z.1, F z.2)

def carrierInverse (z : Algebra) : Algebra := (z.1⁻¹, z.2⁻¹)

theorem directedEmbedding_characters (z : ℂ) :
    (directedEmbedding z).1 = z ∧ (directedEmbedding z).2 = conj z := ⟨rfl, rfl⟩

theorem directedEmbedding_formula (z : ℂ) :
    directedEmbedding z = carrierScalar (z.re : ℂ) +
      carrierScalar (Complex.I * z.im) * generator := by
  apply Prod.ext <;> apply Complex.ext <;> simp [directedEmbedding, carrierScalar, generator]

theorem directedEmbedding_injective : Function.Injective directedEmbedding := by
  intro x y h
  exact congrArg Prod.fst h

theorem directedEmbedding_reality (z : ℂ) :
    reality (directedEmbedding z) = directedEmbedding z := by
  ext <;> simp [directedEmbedding, reality]

/-- The fixed points of the carrier reality are exactly the directed line. -/
theorem carrier_reality_fixed_iff (z : Algebra) :
    reality z = z ↔ ∃ w : ℂ, directedEmbedding w = z := by
  constructor
  · intro h
    refine ⟨z.1, Prod.ext rfl ?_⟩
    change conj z.1 = z.2
    have h2 := congrArg (fun w : Algebra => w.2) h
    exact h2
  · rintro ⟨w, rfl⟩
    exact directedEmbedding_reality w

theorem carrier_even_odd_reconstruction (z : Algebra) :
    carrierScalar (carrierEven z) + carrierScalar (carrierOdd z) * generator = z := by
  ext <;> simp [carrierScalar, carrierEven, carrierOdd, generator] <;> ring

theorem carrier_even_odd_characters (a b : ℂ) :
    carrierEven (carrierScalar a + carrierScalar b * generator) = a ∧
      carrierOdd (carrierScalar a + carrierScalar b * generator) = b := by
  constructor <;> (dsimp [carrierEven, carrierOdd, carrierScalar, generator]; ring)

theorem carrierParity_involutive (z : Algebra) : carrierParity (carrierParity z) = z := rfl

theorem coefficientAdjoint_involutive (z : Algebra) :
    coefficientAdjoint (coefficientAdjoint z) = z := by
  ext <;> simp [coefficientAdjoint]

theorem coefficientAdjoint_generator : coefficientAdjoint generator = generator := by
  ext <;> simp [coefficientAdjoint, generator]

theorem carrier_reality_eq_parity_adjoint (z : Algebra) :
    reality z = carrierParity (coefficientAdjoint z) := rfl

/-- The character norm has the C-star identity for the coefficient adjoint,
which remains distinct from the declared carrier reality. -/
theorem coefficientAdjoint_norm_square (z : Algebra) :
    ‖coefficientAdjoint z * z‖ = ‖z‖ ^ 2 := by
  change ‖star z * z‖ = ‖z‖ ^ 2
  simpa only [pow_two] using CStarRing.norm_star_mul_self (x := z)

theorem carrierFunction_directed (F : ℂ → ℂ) (z : ℂ)
    (hreflect : F (conj z) = conj (F z)) :
    carrierFunction F (directedEmbedding z) = directedEmbedding (F z) := by
  exact Prod.ext rfl hreflect

/-- Agreement of the two calculi is exactly branchwise conjugation
compatibility, rather than a consequence of carrier reconstruction alone. -/
theorem carrierFunction_directed_iff (F : ℂ → ℂ) (z : ℂ) :
    carrierFunction F (directedEmbedding z) = directedEmbedding (F z) ↔
      F (conj z) = conj (F z) := by
  constructor
  · exact fun h => congrArg Prod.snd h
  · exact carrierFunction_directed F z

theorem carrierFunction_reality (F : ℂ → ℂ) (z : Algebra)
    (hreflect : ∀ w : ℂ, F (conj w) = conj (F w)) :
    carrierFunction F (reality z) = reality (carrierFunction F z) := by
  exact Prod.ext (hreflect z.2) (hreflect z.1)

theorem carrierInverse_directed (z : ℂ) :
    carrierInverse (directedEmbedding z) = directedEmbedding z⁻¹ := by
  ext <;> simp [carrierInverse, directedEmbedding]

theorem carrierInverse_mul (z : Algebra) (hplus : z.1 ≠ 0) (hminus : z.2 ≠ 0) :
    carrierInverse z * z = 1 := by
  exact Prod.ext (inv_mul_cancel₀ hplus) (inv_mul_cancel₀ hminus)

theorem carrierInverse_eq_conjugate (D t : ℝ) :
    carrierInverse (directedEmbedding ((D : ℂ) + t * Complex.I)) =
      carrierScalar (((D ^ 2 + t ^ 2)⁻¹ : ℝ) : ℂ) *
        directedEmbedding ((D : ℂ) - t * Complex.I) := by
  have hn : Complex.normSq ((D : ℂ) + t * Complex.I) = D ^ 2 + t ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  have hi : ((D : ℂ) + t * Complex.I)⁻¹ =
      (((D ^ 2 + t ^ 2)⁻¹ : ℝ) : ℂ) * ((D : ℂ) - t * Complex.I) := by
    rw [Complex.inv_def, hn]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [carrierInverse_directed, hi, map_mul]
  congr 1
  apply Prod.ext <;> simp [directedEmbedding, carrierScalar]

theorem directedDenominator_ne_zero {D t : ℝ} (ht : t ≠ 0) :
    (D : ℂ) + t * Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  exact ht hi

theorem directed_regulated_inverse {D η ε : ℝ} (hη : η ^ 2 = 1) (hε : 0 < ε) :
    carrierInverse (directedEmbedding ((D : ℂ) + (η * ε) * Complex.I)) =
      carrierScalar (((D ^ 2 + ε ^ 2)⁻¹ : ℝ) : ℂ) *
        directedEmbedding ((D : ℂ) - (η * ε) * Complex.I) ∧
      carrierInverse (directedEmbedding ((D : ℂ) + (η * ε) * Complex.I)) *
        directedEmbedding ((D : ℂ) + (η * ε) * Complex.I) = 1 := by
  constructor
  · simpa only [mul_pow, hη, one_mul, Complex.ofReal_mul] using carrierInverse_eq_conjugate D (η * ε)
  · have hη0 : η ≠ 0 := by intro h; simp [h] at hη
    have hne := directedDenominator_ne_zero (D := D) (mul_ne_zero hη0 hε.ne')
    simp only [Complex.ofReal_mul] at hne
    apply carrierInverse_mul
    · exact hne
    · intro hz
      apply hne
      have hc := congrArg (starRingEnd ℂ) hz
      simpa [directedEmbedding] using hc

/-- The imaginary directed unit squares to -1. -/
theorem directed_imaginary_unit_sq : directedEmbedding Complex.I ^ 2 = -1 := by
  rw [← map_pow]
  simp

/-- Tagging by the carrier generator is not the directed embedding. -/
theorem central_imaginary_ne_directed : carrierScalar Complex.I ≠ directedEmbedding Complex.I := by
  intro h
  have hi := congrArg (fun z : Algebra => z.2.im) h
  norm_num [carrierScalar, directedEmbedding] at hi

/-- A central factor -i times a reality-fixed value is anti-fixed, as in the
connected functional's reality statement. -/
theorem central_imaginary_anti_fixed (z : Algebra) (hz : reality z = z) :
    reality (carrierScalar (-Complex.I) * z) = -(carrierScalar (-Complex.I) * z) := by
  have h1 : conj z.2 = z.1 := congrArg Prod.fst hz
  have h2 : conj z.1 = z.2 := congrArg Prod.snd hz
  ext <;> simp [carrierScalar, reality, h1, h2]

end UV.Carrier
