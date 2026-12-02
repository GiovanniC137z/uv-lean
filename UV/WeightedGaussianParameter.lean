import UV.WeightedFourGaussian
import UV.WeightedParameterMajorant

/-! The full measurable numerator and all-line Schwinger envelope form of
the Gaussian-to-parameter estimate. -/
noncomputable section
open MeasureTheory Real Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace UV

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty J]

/-- Complex and tensor numerators are handled by their actual norms; no
scalar-sign restriction is needed by the comparison integral. -/
theorem weightedFour_gaussian_norm_bound
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (C : Matrix I J ℝ) (w : I → ℝ) (R : Fin 4 → I → ℝ)
    (hw : ∀ i, 0 < w i) (hC : Function.Injective C.mulVec)
    (N : EuclideanSpace ℝ (J × Fin 4) → F) (hN : Measurable N)
    {CN B D : ℝ} (hCN : 0 ≤ CN) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hNB : ∀ k, ‖N k‖ ≤ CN * (1 + ‖k‖ ^ D))
    (hshift : ∀ s : RoutingRowSet I J, ‖routingFourBasisSolution C R s‖ ≤ B) :
    Integrable (fun k => ‖N k‖ * exp (-weightedFourPhase C w R k)) ∧
    (∫ k : EuclideanSpace ℝ (J × Fin 4), ‖N k‖ * exp (-weightedFourPhase C w R k)) ≤
      (CN * fourGaussianBoundConstant J B D) *
        (1 + ‖(weightedRoutingGram C w)⁻¹‖ ^ (D / 2)) / (weightedRoutingGram C w).det ^ 2 := by
  simpa only [abs_norm] using weightedFour_gaussian_bound C w R hw hC
    (fun k => ‖N k‖) hN.norm hCN hB hD (fun k => by simpa using hNB k) hshift

/-- The literal full parameter majorant follows from the actual loop
integral. Every nonchord envelope is retained, and the explicit coefficient
depends only on the fixed routing, the numerator bound, degree and the
bounded external-data family of subsystem shifts. -/
theorem weightedFour_full_parameter_majorant
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (C : Matrix I J ℝ) (w E : I → ℝ) (R : Fin 4 → I → ℝ)
    (hw : ∀ i, 0 < w i) (hE : ∀ i, 0 ≤ E i) (hC : Function.Injective C.mulVec)
    (N : EuclideanSpace ℝ (J × Fin 4) → F) (hN : Measurable N)
    {CN B D : ℝ} (hCN : 0 ≤ CN) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hNB : ∀ k, ‖N k‖ ≤ CN * (1 + ‖k‖ ^ D))
    (hshift : ∀ t : RoutingRowSet I J, ‖routingFourBasisSolution C R t‖ ≤ B)
    (s : RoutingRowSet I J) (hs : (routingBasisMatrix C s).det ≠ 0) :
    (∏ i, E i) * (∫ k : EuclideanSpace ℝ (J × Fin 4),
      ‖N k‖ * exp (-weightedFourPhase C w R k)) ≤
      (CN * fourGaussianBoundConstant J B D * routingParameterConstant C s (D / 2)) *
        (∏ i, E i) * (∏ i ∈ s.1, (w i) ^ (-2 : ℝ)) *
          (1 + ∑ i ∈ s.1, (w i) ^ (-(D / 2))) := by
  have hG := (weightedFour_gaussian_norm_bound C w R hw hC N hN hCN hB hD hNB hshift).2
  have hP := weightedRoutingGram_full_parameter_majorant C w E hw hE hC s hs
    (show 0 ≤ D / 2 by positivity)
  have hE0 : 0 ≤ ∏ i, E i := Finset.prod_nonneg fun i _ => hE i
  have hCG : 0 ≤ CN * fourGaussianBoundConstant J B D :=
    mul_nonneg hCN (fourGaussianBoundConstant_nonneg hB hD)
  calc
    _ ≤ (∏ i, E i) * ((CN * fourGaussianBoundConstant J B D) *
        (1 + ‖(weightedRoutingGram C w)⁻¹‖ ^ (D / 2)) / (weightedRoutingGram C w).det ^ 2) :=
      mul_le_mul_of_nonneg_left hG hE0
    _ = (CN * fourGaussianBoundConstant J B D) * ((∏ i, E i) *
        ((1 + ‖(weightedRoutingGram C w)⁻¹‖ ^ (D / 2)) / (weightedRoutingGram C w).det ^ 2)) := by ring
    _ ≤ (CN * fourGaussianBoundConstant J B D) *
        (routingParameterConstant C s (D / 2) * (∏ i, E i) *
          (∏ i ∈ s.1, (w i) ^ (-2 : ℝ)) * (1 + ∑ i ∈ s.1, (w i) ^ (-(D / 2)))) :=
      mul_le_mul_of_nonneg_left hP hCG
    _ = _ := by ring

end UV
