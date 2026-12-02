import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Exact norm of a real radial rank-one operator on Euclidean four-space. -/

noncomputable section
open scoped RealInnerProductSpace
namespace UV

def radialRankOneOperator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : ℝ) (u : E) : E →L[ℝ] E :=
  a • ContinuousLinearMap.id ℝ E + b • (innerSL ℝ u).smulRight u

theorem radialRankOneOperator_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : ℝ) (u x : E) :
    radialRankOneOperator a b u x = a • x + (b * ⟪u, x⟫) • u := by
  simp [radialRankOneOperator, smul_smul]

theorem radialRankOneOperator_norm_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : ℝ) (u v : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ‖radialRankOneOperator a b u‖ = max |a| |a + b| := by
  let K := max |a| |a + b|
  have hK : 0 ≤ K := (abs_nonneg a).trans (le_max_left _ _)
  have ha : a ^ 2 ≤ K ^ 2 := by
    have := sq_le_sq₀ (abs_nonneg a) hK |>.2 (le_max_left |a| |a+b|)
    simpa only [sq_abs] using this
  have hab : (a+b)^2 ≤ K^2 := by
    have := sq_le_sq₀ (abs_nonneg (a+b)) hK |>.2 (le_max_right |a| |a+b|)
    simpa only [sq_abs] using this
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro x
    have hp : ⟪u,x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h := norm_inner_le_norm (𝕜 := ℝ) u x
      rw [hu, one_mul, Real.norm_eq_abs] at h
      have hs := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).2 h
      simpa only [sq_abs] using hs
    have he : ‖radialRankOneOperator a b u x‖ ^ 2 =
        a^2 * (‖x‖^2 - ⟪u,x⟫^2) + (a+b)^2 * ⟪u,x⟫^2 := by
      rw [radialRankOneOperator_apply, norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
        hu, mul_one, real_inner_comm x u, mul_pow, sq_abs]
      ring
    have hsq : ‖radialRankOneOperator a b u x‖ ^ 2 ≤ (K * ‖x‖)^2 := by
      rw [he]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hp),
        mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg ⟪u,x⟫)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).1 hsq
  · apply max_le
    · have h := (radialRankOneOperator a b u).le_opNorm v
      simpa [radialRankOneOperator_apply, huv, hv, norm_smul] using h
    · have h := (radialRankOneOperator a b u).le_opNorm u
      simpa [radialRankOneOperator_apply, real_inner_self_eq_norm_sq, hu,
        ← add_smul, norm_smul] using h

theorem euclidean_four_exists_unit_orthogonal (u : (EuclideanSpace ℝ (Fin 4))) (hu : u ≠ 0) :
    ∃ v : (EuclideanSpace ℝ (Fin 4)), ‖v‖ = 1 ∧ ⟪u,v⟫ = 0 := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3 hu
  refine ⟨(b 0 : (EuclideanSpace ℝ (Fin 4))), ?_, ?_⟩
  · exact b.norm_eq_one 0
  · exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).property)

theorem radialRankOneOperator_norm (a b : ℝ) (k : (EuclideanSpace ℝ (Fin 4))) :
    ‖radialRankOneOperator a b k‖ = max |a| |a + b * ‖k‖^2| := by
  by_cases hk : k = 0
  · subst k
    have hz : radialRankOneOperator a b (0 : EuclideanSpace ℝ (Fin 4)) =
        a • ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext
      intro x
      simp [radialRankOneOperator_apply]
    simp [hz, norm_smul]
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  let u : (EuclideanSpace ℝ (Fin 4)) := ‖k‖⁻¹ • k
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  obtain ⟨v,hv,huv⟩ := euclidean_four_exists_unit_orthogonal u (by
    intro h; simp [h] at hu)
  have he : radialRankOneOperator a b k = radialRankOneOperator a (b * ‖k‖^2) u := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [radialRankOneOperator_apply, u, real_inner_smul_left, smul_smul]
    congr 1
    congr 1
    field_simp
  rw [he, radialRankOneOperator_norm_unit _ _ _ _ hu hv huv]

end UV
