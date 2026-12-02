import UV.LegendreBRST
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The even linear cotangent lift on arbitrary modules.  Neither the
field space nor its dual is assumed finite dimensional.  Evaluation is kept
in the source-first order; parity preservation is used explicitly for the
signed antifield term. -/

noncomputable section

namespace UV

variable {R V A : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup A] [Module R A]

/-- Pull a physical source/antifield covector back to auxiliary fields. -/
def cotangentSourcePull (T : V ≃ₗ[R] V) (α : V →ₗ[R] A) : V →ₗ[R] A :=
  α.comp T.toLinearMap

/-- The canonical map of a field and its independent antifield. -/
def evenCotangentLift (T : V ≃ₗ[R] V) (p : V × (V →ₗ[R] A)) : V × (V →ₗ[R] A) :=
  (T p.1, p.2.comp T.symm.toLinearMap)

theorem cotangent_source_pairing (T : V ≃ₗ[R] V) (J : V →ₗ[R] A) (ψ : V) :
    cotangentSourcePull T J ψ = J (T ψ) := rfl

theorem cotangent_field_antifield_pairing (T : V ≃ₗ[R] V)
    (antifield : V →ₗ[R] A) (variation : V) :
    cotangentSourcePull T antifield variation = antifield (T variation) := rfl

theorem cotangent_lift_evaluation (T : V ≃ₗ[R] V) (p : V × (V →ₗ[R] A)) :
    (evenCotangentLift T p).2 (evenCotangentLift T p).1 = p.2 p.1 := by
  simp only [evenCotangentLift, LinearMap.comp_apply, LinearEquiv.coe_coe, T.symm_apply_apply]

theorem cotangent_lift_inverse (T : V ≃ₗ[R] V) (p : V × (V →ₗ[R] A)) :
    evenCotangentLift T.symm (evenCotangentLift T p) = p := by
  ext
  · simp only [evenCotangentLift, T.symm_apply_apply]
  · simp only [evenCotangentLift, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, T.symm_apply_apply]

/-- The parity operator multiplies each field component by its declared
Koszul sign.  An even field map commutes with this operator. -/
theorem cotangent_signed_antifield_pairing (T : V ≃ₗ[R] V)
    (parity : V →ₗ[R] V) (hT : ∀ v, T (parity v) = parity (T v))
    (antifield : V →ₗ[R] A) (brstVariation : V) :
    cotangentSourcePull T antifield (parity brstVariation) =
      antifield (parity (T brstVariation)) := by
  rw [cotangent_source_pairing, hT]

/-- The complete canonical field/antifield contraction is preserved,
without interchanging factors in the graded coefficient algebra. -/
def cotangentCanonicalPairing (p q : V × (V →ₗ[R] A)) : A :=
  q.2 p.1 - p.2 q.1

theorem cotangent_canonical_pairing_preserved
    (T : V ≃ₗ[R] V) (p q : V × (V →ₗ[R] A)) :
    cotangentCanonicalPairing (evenCotangentLift T p) (evenCotangentLift T q) =
      cotangentCanonicalPairing p q := by
  simp only [cotangentCanonicalPairing, evenCotangentLift, LinearMap.comp_apply,
    LinearEquiv.coe_coe, T.symm_apply_apply]

/-- The canonical antibracket is the difference of these two ordered
gradient contractions.  Right and left gradients are kept independent,
so this statement retains the declared derivative convention. -/
theorem cotangent_canonical_antibracket_contractions
    (T : V ≃ₗ[R] V) (rightFieldF leftFieldG : V →ₗ[R] A)
    (leftAntifieldG rightAntifieldF : V) :
    (rightFieldF.comp T.symm.toLinearMap) (T leftAntifieldG) -
      (leftFieldG.comp T.symm.toLinearMap) (T rightAntifieldF) =
        rightFieldF leftAntifieldG - leftFieldG rightAntifieldF := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, T.symm_apply_apply]

end UV
