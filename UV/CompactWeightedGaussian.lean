import UV.WeightedGaussianParameter

/-! Uniformity in the source compact external data is derived from the
finite family of actual selected subsystem solutions. -/
noncomputable section
open MeasureTheory Set Real Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace UV

variable {I J P : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [TopologicalSpace P]

omit [Fintype I] [DecidableEq I] in
theorem routingFourBasisSolution_continuous (C : Matrix I J ℝ)
    (R : P → Fin 4 → I → ℝ)
    (hR : ∀ c i, Continuous (fun p => R p c i)) (s : RoutingRowSet I J) :
    Continuous (fun p => routingFourBasisSolution C (R p) s) := by
  unfold routingFourBasisSolution routingBasisSolution routingBasisVector Matrix.mulVec dotProduct
  apply (PiLp.continuous_toLp 2 (fun _ : J × Fin 4 => ℝ)).comp
  apply continuous_pi
  intro jc
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (hR jc.2 _)

omit [DecidableEq I] in
theorem routingFourBasisSolution_compact_bound (C : Matrix I J ℝ)
    (R : P → Fin 4 → I → ℝ)
    (hR : ∀ c i, Continuous (fun p => R p c i)) {K : Set P} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : RoutingRowSet I J, ∀ p ∈ K,
      ‖routingFourBasisSolution C (R p) s‖ ≤ B := by
  have hs : ∀ s : RoutingRowSet I J, ∃ b : ℝ, ∀ p ∈ K,
      ‖routingFourBasisSolution C (R p) s‖ ≤ b := by
    intro s
    obtain ⟨b, hb⟩ := hK.bddAbove_image
      (routingFourBasisSolution_continuous C R hR s).norm.continuousOn
    exact ⟨b, fun p hp => hb ⟨p, hp, rfl⟩⟩
  choose b hb using hs
  refine ⟨∑ s : RoutingRowSet I J, max (b s) 0,
    Finset.sum_nonneg (fun s _ => le_max_right _ _), ?_⟩
  intro s p hp
  exact (hb s p hp).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun t _ => le_max_right (b t) 0) (Finset.mem_univ s)))

/-- The actual full four-component shift is uniformly bounded even when
positive widths approach zero at different rates. -/
theorem weightedFourShift_uniform_compact_bound (C : Matrix I J ℝ)
    (hC : Function.Injective C.mulVec) (R : P → Fin 4 → I → ℝ)
    (hR : ∀ c i, Continuous (fun p => R p c i)) {K : Set P} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : I → ℝ), (∀ i, 0 < w i) → ∀ p ∈ K,
      ‖weightedFourShift C w (R p)‖ ≤ B := by
  obtain ⟨B, hB, hsol⟩ := routingFourBasisSolution_compact_bound C R hR hK
  exact ⟨B, hB, fun w hw p hp => weightedFourShift_convex_norm_bound C w (R p) hw hC
    (fun s => hsol s p hp)⟩

/-- The Gaussian bound is uniform over the original compact external
data and every positive width vector, with its constant constructed from
the actual finite selected-family bound. -/
theorem weightedFour_gaussian_uniform_compact [Nonempty J]
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (C : Matrix I J ℝ) (hC : Function.Injective C.mulVec)
    (R : P → Fin 4 → I → ℝ) (hR : ∀ c i, Continuous (fun p => R p c i))
    {K : Set P} (hK : IsCompact K)
    (N : P → EuclideanSpace ℝ (J × Fin 4) → F) (hN : ∀ p ∈ K, Measurable (N p))
    {CN D : ℝ} (hCN : 0 ≤ CN) (hD : 0 ≤ D)
    (hNB : ∀ p ∈ K, ∀ k, ‖N p k‖ ≤ CN * (1 + ‖k‖ ^ D)) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ (w : I → ℝ), (∀ i, 0 < w i) → ∀ p ∈ K,
      Integrable (fun k => ‖N p k‖ * exp (-weightedFourPhase C w (R p) k)) ∧
      (∫ k : EuclideanSpace ℝ (J × Fin 4), ‖N p k‖ * exp (-weightedFourPhase C w (R p) k)) ≤
        CG * (1 + ‖(weightedRoutingGram C w)⁻¹‖ ^ (D / 2)) / (weightedRoutingGram C w).det ^ 2 := by
  obtain ⟨B, hB, hsol⟩ := routingFourBasisSolution_compact_bound C R hR hK
  refine ⟨CN * fourGaussianBoundConstant J B D,
    mul_nonneg hCN (fourGaussianBoundConstant_nonneg hB hD), ?_⟩
  intro w hw p hp
  exact weightedFour_gaussian_norm_bound C w (R p) hw hC (N p) (hN p hp) hCN hB hD
    (hNB p hp) (fun s => hsol s p hp)

/-- The source parameter bound has a single constant valid throughout
the positive orthant and the full compact external-data set. -/
theorem weightedFour_parameter_uniform_compact [Nonempty J]
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (C : Matrix I J ℝ) (hC : Function.Injective C.mulVec)
    (R : P → Fin 4 → I → ℝ) (hR : ∀ c i, Continuous (fun p => R p c i))
    {K : Set P} (hK : IsCompact K)
    (N : P → EuclideanSpace ℝ (J × Fin 4) → F) (hN : ∀ p ∈ K, Measurable (N p))
    {CN D : ℝ} (hCN : 0 ≤ CN) (hD : 0 ≤ D)
    (hNB : ∀ p ∈ K, ∀ k, ‖N p k‖ ≤ CN * (1 + ‖k‖ ^ D))
    (s : RoutingRowSet I J) (hs : (routingBasisMatrix C s).det ≠ 0) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ (w E : I → ℝ), (∀ i, 0 < w i) → (∀ i, 0 ≤ E i) →
      ∀ p ∈ K, (∏ i, E i) * (∫ k : EuclideanSpace ℝ (J × Fin 4),
        ‖N p k‖ * exp (-weightedFourPhase C w (R p) k)) ≤
      CG * (∏ i, E i) * (∏ i ∈ s.1, (w i) ^ (-2 : ℝ)) *
        (1 + ∑ i ∈ s.1, (w i) ^ (-(D / 2))) := by
  obtain ⟨B, hB, hsol⟩ := routingFourBasisSolution_compact_bound C R hR hK
  have hparam : 0 ≤ routingParameterConstant C s (D / 2) := by
    unfold routingParameterConstant
    positivity
  refine ⟨CN * fourGaussianBoundConstant J B D * routingParameterConstant C s (D / 2),
    mul_nonneg (mul_nonneg hCN (fourGaussianBoundConstant_nonneg hB hD)) hparam, ?_⟩
  intro w E hw hE p hp
  exact weightedFour_full_parameter_majorant C w E (R p) hw hE hC (N p) (hN p hp)
    hCN hB hD (hNB p hp) (fun t => hsol t p hp) s hs

end UV
