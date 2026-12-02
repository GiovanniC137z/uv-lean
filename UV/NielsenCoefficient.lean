import UV.LegendreBRST
import UV.CarrierStructure

/-! The odd Nielsen coefficient is extracted from the actual canonical
antibracket.  The gauge-parameter extension is a source hypothesis; its
coefficient and its sign are conclusions.  Coordinate mixed-partial laws
retain the graded signs and evaluation is made at the odd coordinate zero.
-/

noncomputable section
open scoped BigOperators

namespace UV

variable {I A : Type*} [Fintype I] [DecidableEq I]
  [Ring A] [Algebra ℚ A] {σ : GradingInvolution A} {ε : I → Bool}

/-- An independent odd derivative differentiates one half of the even
canonical master expression to minus its Hamiltonian insertion. -/
theorem odd_derivative_canonical_master
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ) (D : GradedDerivative σ true)
    (hcomm : ∀ j x, D.d ((c.coordD j).d x) =
      koszulSign (bvCoordinateParity ε j) • (c.coordD j).d (D.d x))
    {Γ : A} (hΓ : σ.parity Γ = Γ) :
    D.d ((1 / 2 : ℚ) • canonicalAntibracket c Γ Γ) =
      -canonicalAntibracket c Γ (D.d Γ) := by
  rw [canonical_antibracket_even c hA hΓ, smul_smul]
  norm_num
  simp only [canonicalAntibracket, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rightGradedDerivative_of_even _ hΓ]
  rw [smul_mul_assoc, map_smul, D.leibniz]
  have hfield := gradedDerivative_homogeneous_value (p := false)
    (c.coordD (Sum.inl i)) (by simpa [koszulSign] using hΓ)
  have haf := gradedDerivative_homogeneous_value (p := false)
    (c.coordD (Sum.inr i)) (by simpa [koszulSign] using hΓ)
  have hDG := gradedDerivative_homogeneous_value (p := false) D
    (by simpa [koszulSign] using hΓ)
  have hDF := gradedDerivative_homogeneous_value (p := true)
    (c.coordD (Sum.inl i)) (by simpa [koszulSign] using hDG)
  rw [hcomm, hcomm]
  cases hi : ε i
  · simp [bvCoordinateParity, hi, koszulSign] at hfield haf hDF ⊢
    rw [hfield]
    have hc := hA.commute true ((c.coordD (Sum.inl i)).d (D.d Γ))
      (by simpa [koszulSign] using hDF) ((c.coordD (Sum.inr i)).d Γ)
    simp only [ite_true, haf, neg_mul] at hc
    rw [hc]
  · simp [bvCoordinateParity, hi, koszulSign] at hfield haf hDF ⊢
    rw [hfield]
    have hc := hA.commute false ((c.coordD (Sum.inr i)).d Γ)
      (by simpa [koszulSign] using haf) ((c.coordD (Sum.inl i)).d (D.d Γ))
    simp only [Bool.false_eq_true, ite_false] at hc
    rw [hc]
    noncomm_ring

/-- `χ=0` means a genuine algebra evaluation map.  The term left over from
the derivative of `χ ∂ζΓ` vanishes by this evaluation, not by discarding an
odd coefficient by hand. -/
theorem nielsen_identity_from_extended_ST
    {B : Type*} [Ring B] [Algebra ℚ B]
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ) (Dχ : GradedDerivative σ true)
    (hcomm : ∀ j x, Dχ.d ((c.coordD j).d x) =
      koszulSign (bvCoordinateParity ε j) • (c.coordD j).d (Dχ.d x))
    (atZero : A →ₐ[ℚ] B) (Γ χ dζΓ : A)
    (hΓ : σ.parity Γ = Γ) (hχ : σ.parity χ = -χ)
    (hcoordinate : Dχ.d χ = 1) (hzero : atZero χ = 0)
    (hextended : (1 / 2 : ℚ) • canonicalAntibracket c Γ Γ + χ * dζΓ = 0) :
    atZero dζΓ = atZero (canonicalAntibracket c Γ (Dχ.d Γ)) := by
  have h := congrArg (fun f => atZero (Dχ.d f)) hextended
  dsimp only at h
  rw [map_add, odd_derivative_canonical_master c hA Dχ hcomm hΓ,
    Dχ.leibniz, hcoordinate, if_pos rfl, hχ, one_mul,
    map_zero, map_zero, map_add, map_neg, map_add, map_mul, map_neg, hzero,
    neg_zero, zero_mul, add_zero] at h
  exact (neg_add_eq_zero.mp h).symm

/-- Both independently proved component identities reconstruct the carrier
identity.  No fixed even or odd carrier parity is assigned to Γ. -/
theorem carrier_nielsen_reconstruction
    (dplus dminus bplus bminus : ℂ)
    (hplus : dplus = bplus) (hminus : dminus = bminus) :
    Carrier.quotientCharacterEquiv.symm (dplus, dminus) =
      Carrier.projectorPlus * Carrier.quotientCharacterEquiv.symm (bplus, bplus) +
      Carrier.projectorMinus * Carrier.quotientCharacterEquiv.symm (bminus, bminus) := by
  apply Carrier.quotientCharacterEquiv.injective
  simp only [map_add, map_mul, AlgEquiv.apply_symm_apply,
    Carrier.projectorPlus, Carrier.projectorMinus]
  ext <;> simp [hplus, hminus]

/-- The same reconstruction holds for the complete graded coefficient
algebra, not only for its bosonic complex body. -/
theorem graded_carrier_nielsen_reconstruction
    {B : Type*} [Ring B] (dplus dminus bplus bminus : B)
    (hplus : dplus = bplus) (hminus : dminus = bminus) :
    (dplus, dminus) = (1, 0) * (bplus, bplus) + (0, 1) * (bminus, bminus) := by
  ext <;> simp [hplus, hminus]

end UV
