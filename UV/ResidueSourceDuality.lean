import UV.PhysicalResidue

/-! Uniqueness of the dual source for a commuting physical field multiplet,
using the physical state pairing on the channel. -/

noncomputable section
namespace UV
open Matrix
open scoped InnerProductSpace

/-- Requiring the measured two-ended pairing for all transformed fields
determines the inverse-adjoint source uniquely. Applies to real and complex
physical Hilbert spaces and to changes between distinct field bases. -/
theorem physical_source_dual_iff {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E ≃L[𝕜] F) (J : E) (J' : F) :
    (∀ φ, ⟪J', T φ⟫_𝕜 + ⟪T φ, J'⟫_𝕜 = ⟪J, φ⟫_𝕜 + ⟪φ, J⟫_𝕜) ↔
      J' = T.symm.toContinuousLinearMap.adjoint J := by
  let J₀ := T.symm.toContinuousLinearMap.adjoint J
  have h₀ (φ : E) : ⟪J₀, T φ⟫_𝕜 + ⟪T φ, J₀⟫_𝕜 = ⟪J, φ⟫_𝕜 + ⟪φ, J⟫_𝕜 := by
    rw [show J₀ = T.symm.toContinuousLinearMap.adjoint J from rfl,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    simp
  refine ⟨fun h => ?_, fun he φ => he ▸ h₀ φ⟩
  let d := J' - J₀
  have h₁ := h (T.symm d)
  have h₂ := h₀ (T.symm d)
  rw [T.apply_symm_apply] at h₁ h₂
  have hz : ⟪d,d⟫_𝕜 + ⟪d,d⟫_𝕜 = 0 := by
    calc
      _ = ⟪J', d⟫_𝕜 - ⟪J₀, d⟫_𝕜 + (⟪d,J'⟫_𝕜 - ⟪d,J₀⟫_𝕜) := by rw [← inner_sub_left, ← inner_sub_right]
      _ = 0 := by linear_combination h₁ - h₂
  have hself : ⟪d,d⟫_𝕜 = 0 := by
    rw [← two_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Entrywise matrix realization. Each endpoint pairing is individually
preserved, so their sum is preserved as in the manuscript. -/
theorem physical_source_matrix_endpoints {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (T : (Matrix n n 𝕜)ˣ) (J φ : n → 𝕜) :
    let J' := ((↑(T⁻¹) : Matrix n n 𝕜).conjTranspose).mulVec J
    let φ' := (T : Matrix n n 𝕜).mulVec φ
    star J' ⬝ᵥ φ' = star J ⬝ᵥ φ ∧ star φ' ⬝ᵥ J' = star φ ⬝ᵥ J := by
  dsimp only
  have h : star (((↑(T⁻¹) : Matrix n n 𝕜).conjTranspose).mulVec J) ⬝ᵥ (T : Matrix n n 𝕜).mulVec φ =
      star J ⬝ᵥ φ := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  refine ⟨h, ?_⟩
  rw [Matrix.star_dotProduct, h, ← Matrix.star_dotProduct]

/-- In real coefficient coordinates the inverse adjoint is the inverse transpose. -/
theorem physical_source_real_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (T : (Matrix n n ℝ)ˣ) (J φ : n → ℝ) :
    ((↑(T⁻¹) : Matrix n n ℝ).transpose).mulVec J ⬝ᵥ (T : Matrix n n ℝ).mulVec φ =
      J ⬝ᵥ φ := by
  simpa using (physical_source_matrix_endpoints T J φ).1

end UV
