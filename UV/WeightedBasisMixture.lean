import UV.RectangularCauchyBinet

/-! The source's exact finite convex representation of the weighted
least-squares shift and routing-dependent determinant lower bound. -/
noncomputable section
open scoped BigOperators Matrix
open Matrix

namespace UV

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def routingBasisMatrix (C : Matrix I J ℝ) (s : RoutingRowSet I J) : Matrix J J ℝ :=
  C.submatrix (fun j => (routingRowEnum s j).1) id

def routingBasisVector (R : I → ℝ) (s : RoutingRowSet I J) : J → ℝ :=
  fun j => R (routingRowEnum s j).1

def routingBasisMass (C : Matrix I J ℝ) (w : I → ℝ) (s : RoutingRowSet I J) : ℝ :=
  (routingBasisMatrix C s).det ^ 2 * ∏ i ∈ s.1, w i

def routingBasisProbability (C : Matrix I J ℝ) (w : I → ℝ) (s : RoutingRowSet I J) : ℝ :=
  routingBasisMass C w s / (weightedRoutingGram C w).det

def routingBasisSolution (C : Matrix I J ℝ) (R : I → ℝ) (s : RoutingRowSet I J) : J → ℝ :=
  (routingBasisMatrix C s)⁻¹ *ᵥ routingBasisVector R s

omit [Fintype I] [DecidableEq I] in
theorem routingBasisMass_nonneg (C : Matrix I J ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (s : RoutingRowSet I J) : 0 ≤ routingBasisMass C w s := by
  unfold routingBasisMass
  exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => hw i)

theorem routingBasisMass_sum (C : Matrix I J ℝ) (w : I → ℝ) :
    (∑ s : RoutingRowSet I J, routingBasisMass C w s) = (weightedRoutingGram C w).det :=
  (weightedRoutingGram_cauchy_binet C w).symm

theorem routingBasisProbability_nonneg (C : Matrix I J ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) (s : RoutingRowSet I J) :
    0 ≤ routingBasisProbability C w s := by
  exact div_nonneg (routingBasisMass_nonneg C w (fun i => (hw i).le) s)
    (weightedRoutingGram_det_pos C w hw hC).le

theorem routingBasisProbability_sum (C : Matrix I J ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) :
    (∑ s : RoutingRowSet I J, routingBasisProbability C w s) = 1 := by
  simp only [routingBasisProbability, ← Finset.sum_div, routingBasisMass_sum]
  exact div_self (weightedRoutingGram_det_pos C w hw hC).ne'

theorem routingBasisProbability_singular (C : Matrix I J ℝ) (w : I → ℝ)
    (s : RoutingRowSet I J) (hs : (routingBasisMatrix C s).det = 0) :
    routingBasisProbability C w s = 0 := by
  simp [routingBasisProbability, routingBasisMass, hs]

omit [Fintype I] [DecidableEq I] in
theorem routingBasis_cramer_weighted (C : Matrix I J ℝ) (w R : I → ℝ)
    (s : RoutingRowSet I J) (j : J) :
    (routingBasisMatrix C s).det * (routingBasisMatrix (C.updateCol j R) s).det *
      (∏ i ∈ s.1, w i) = routingBasisMass C w s * routingBasisSolution C R s j := by
  have hcol : routingBasisMatrix (C.updateCol j R) s =
      (routingBasisMatrix C s).updateCol j (routingBasisVector R s) := by
    ext k l
    simp [routingBasisMatrix, routingBasisVector, Matrix.updateCol_apply]
  by_cases hs : (routingBasisMatrix C s).det = 0
  · simp [routingBasisMass, hs]
  · have h := congrFun ((routingBasisMatrix C s).det_smul_inv_mulVec_eq_cramer
        (routingBasisVector R s) (isUnit_iff_ne_zero.mpr hs)) j
    rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at h
    change (routingBasisMatrix C s).det * routingBasisSolution C R s j = _ at h
    rw [hcol, ← h]
    unfold routingBasisMass
    ring

/-- Exact source convex-mixture identity, written over all row sets. Singular
sets carry zero weight, so this is identically the sum over invertible minors. -/
theorem weightedRoutingShift_convex_mixture (C : Matrix I J ℝ) (w R : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) :
    weightedRoutingShift C w R = ∑ s : RoutingRowSet I J,
      routingBasisProbability C w s • routingBasisSolution C R s := by
  ext j
  rw [weightedRoutingShift_cramer_expansion C w R hw hC]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ s, (routingBasisMatrix C s).det *
    (routingBasisMatrix (C.updateCol j R) s).det * ∏ i ∈ s.1, w i) /
      (weightedRoutingGram C w).det = _
  simp_rw [routingBasis_cramer_weighted]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  unfold routingBasisProbability
  ring

/-- The actual finite set of weights is a probability vector. -/
theorem routingBasisProbability_le_one (C : Matrix I J ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) (s : RoutingRowSet I J) :
    routingBasisProbability C w s ≤ 1 := by
  rw [← routingBasisProbability_sum C w hw hC]
  exact Finset.single_le_sum (fun t _ => routingBasisProbability_nonneg C w hw hC t)
    (Finset.mem_univ s)

/-- The shift is bounded by a width-independent finite sum of actual square
subsystem solutions; no relative lower bound on widths occurs. -/
theorem weightedRoutingShift_width_independent_bound (C : Matrix I J ℝ) (w R : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) :
    ‖weightedRoutingShift C w R‖ ≤ ∑ s : RoutingRowSet I J, ‖routingBasisSolution C R s‖ := by
  rw [weightedRoutingShift_convex_mixture C w R hw hC]
  calc
    _ ≤ ∑ s : RoutingRowSet I J,
        ‖routingBasisProbability C w s • routingBasisSolution C R s‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      rw [norm_smul, Real.norm_of_nonneg (routingBasisProbability_nonneg C w hw hC s)]
      exact mul_le_of_le_one_left (norm_nonneg _) (routingBasisProbability_le_one C w hw hC s)

/-- A sharp convex-hull bound when the finitely many actual subsystem
solutions are bounded by the source's compact-external-data constant. -/
theorem weightedRoutingShift_convex_norm_bound (C : Matrix I J ℝ) (w R : I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec) {B : ℝ}
    (hB : ∀ s : RoutingRowSet I J, ‖routingBasisSolution C R s‖ ≤ B) :
    ‖weightedRoutingShift C w R‖ ≤ B := by
  rw [weightedRoutingShift_convex_mixture C w R hw hC]
  calc
    _ ≤ ∑ s : RoutingRowSet I J,
        ‖routingBasisProbability C w s • routingBasisSolution C R s‖ := norm_sum_le _ _
    _ ≤ ∑ s : RoutingRowSet I J, routingBasisProbability C w s * B := by
      apply Finset.sum_le_sum
      intro s _
      rw [norm_smul, Real.norm_of_nonneg (routingBasisProbability_nonneg C w hw hC s)]
      exact mul_le_mul_of_nonneg_left (hB s) (routingBasisProbability_nonneg C w hw hC s)
    _ = B := by rw [← Finset.sum_mul, routingBasisProbability_sum C w hw hC, one_mul]

/-- The determinant half of `eq:chord-bounds`, for any selected row set. -/
theorem weightedRoutingGram_selected_determinant_lower (C : Matrix I J ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (s : RoutingRowSet I J) :
    |(routingBasisMatrix C s).det| ^ 2 * (∏ i ∈ s.1, w i) ≤
      (weightedRoutingGram C w).det := by
  rw [sq_abs, ← routingBasisMass_sum]
  exact Finset.single_le_sum (fun t _ => routingBasisMass_nonneg C w hw t) (Finset.mem_univ s)

end UV
