import UV.CompletionWilsonSoftRadiusSpatial
import UV.CompletionWilsonSoftHistoryMeasure

/-! Measurability and finite bounds for the actual determinant coefficients.

The electric chain rule evaluates its first and second derivatives
at the same zero-photon source. The coordinate vector of that source
is explicitly measurable and uniformly bounded on the physical
history cube. The finite-dimensional derivative functions are
continuous, so compactness supplies bounds for the actual coefficients.
No coefficient regularity or source equality is assumed.
-/

noncomputable section
open Classical MeasureTheory Finset Filter Set Metric
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot
private abbrev Mtorus := normalizedTorusVolume

def softRadiusZeroSource {R : ℝ} (hR : 1 ≤ R) (M w : ℝ) (h : SoftHistory) : TraceKernel Slot :=
  softRestoredSource hR M w 1 h 0 0 (0, 0)

def softFiniteCoordinatesMap (s : Finset Slot) :
    TraceKernel Slot →L[ℝ] (SoftFiniteCoordinate s → ℝ) :=
  ContinuousLinearMap.pi (softFiniteCoordinateMap s)

theorem soft_radius_zero_coordinates_measurable {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M w : ℝ) :
    Measurable (fun h : SoftHistory => softFiniteCoordinates s (softRadiusZeroSource hR M w h)) := by
  apply measurable_pi_lambda
  intro i
  have observation : Measurable (fun h : SoftHistory =>
      softFiniteObservation s i.1 (softRadiusZeroSource hR M w h)) := by
    cases i.1 with
    | inl u => exact soft_first_trace_history_measurable R M w 1 0 0 (0, 0)
    | inr ij => exact soft_hs_entry_history_measurable hR M w 1 0 0 (0, 0) ij.1.val ij.2.val
  simpa only [soft_finite_coordinate_projection] using
    (softCoordinateProjection i.2).continuous.measurable.comp observation

theorem soft_radius_zero_source_bound {R : ℝ} (hR : 1 ≤ R) (M : ℝ)
    {w : ℝ} (hw : 0 ≤ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SoftHistory, (∀ j, h j ∈ Icc (1 : ℝ) 2) →
      ‖softRadiusZeroSource hR M w h‖ ≤ C := by
  obtain ⟨C, hC, bound⟩ := soft_radius_mark_norm_budget hR M hw
  let X := fun (_ : Fin 4) (_ : Bool) (_ : Torus) => (0 : ℝ)
  have mx : ∀ j b, Measurable (X j b) := fun _ _ => measurable_const
  have mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus := by
    intro j b n
    exact memLp_const (abs (0 : ℝ) ^ n)
  refine ⟨C * 16, mul_nonneg hC (by norm_num), ?_⟩
  intro h hh
  have hb := bound h hh mx mom 0 0
  rw [soft_radius_measured_zero hR M w 1 h 0 0] at hb
  simpa only [mark_size_zero, softRadiusZeroSource] using hb

theorem soft_radius_zero_coordinates_bound {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SoftHistory, (∀ j, h j ∈ Icc (1 : ℝ) 2) →
      ‖softFiniteCoordinates s (softRadiusZeroSource hR M w h)‖ ≤ C := by
  obtain ⟨C, hC, bound⟩ := soft_radius_zero_source_bound hR M hw
  refine ⟨‖softFiniteCoordinatesMap s‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro h hh
  exact ((softFiniteCoordinatesMap s).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (bound h hh) (norm_nonneg _))

theorem soft_finite_coefficient_continuous (s : Finset Slot) (i j : SoftFiniteCoordinate s) :
    Continuous (fun r : SoftFiniteCoordinate s → ℝ =>
      fderiv ℝ (softFiniteWeight s) r (Pi.single i 1)) ∧
      Continuous (fun r : SoftFiniteCoordinate s → ℝ =>
        (fderiv ℝ (fderiv ℝ (softFiniteWeight s)) r (Pi.single i 1)) (Pi.single j 1)) := by
  have first := (contDiff_infty.mp (soft_finite_weight_smooth s) 2).fderiv_right
    (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  have second := first.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)
  exact ⟨first.continuous.clm_apply continuous_const,
    (second.continuous.clm_apply continuous_const).clm_apply continuous_const⟩

theorem soft_radius_continuous_coefficient_control {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (f : (SoftFiniteCoordinate s → ℝ) → ℂ) (hf : Continuous f) :
    Measurable (fun h : SoftHistory => f (softFiniteCoordinates s (softRadiusZeroSource hR M w h))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SoftHistory, (∀ j, h j ∈ Icc (1 : ℝ) 2) →
        ‖f (softFiniteCoordinates s (softRadiusZeroSource hR M w h))‖ ≤ C := by
  classical
  obtain ⟨K, _, bound⟩ := soft_radius_zero_coordinates_bound hR s M hw
  obtain ⟨C, cap⟩ := (isCompact_closedBall (0 : SoftFiniteCoordinate s → ℝ) K).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨hf.measurable.comp (soft_radius_zero_coordinates_measurable hR s M w),
    max 0 C, le_max_left _ _, fun h hh => ?_⟩
  apply (cap _ ?_).trans (le_max_right _ _)
  simpa only [Metric.mem_closedBall, dist_zero_right] using bound h hh

theorem soft_radius_first_coefficient_control {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M : ℝ) {w : ℝ} (hw : 0 ≤ w) (i : SoftFiniteCoordinate s) :
    Measurable (fun h : SoftHistory => softFiniteFirstCoefficient s (softRadiusZeroSource hR M w h) i) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SoftHistory, (∀ j, h j ∈ Icc (1 : ℝ) 2) →
        ‖softFiniteFirstCoefficient s (softRadiusZeroSource hR M w h) i‖ ≤ C :=
  soft_radius_continuous_coefficient_control hR s M hw _
    (soft_finite_coefficient_continuous s i i).1

theorem soft_radius_second_coefficient_control {R : ℝ} (hR : 1 ≤ R)
    (s : Finset Slot) (M : ℝ) {w : ℝ} (hw : 0 ≤ w) (i j : SoftFiniteCoordinate s) :
    Measurable (fun h : SoftHistory => softFiniteSecondCoefficient s (softRadiusZeroSource hR M w h) i j) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SoftHistory, (∀ a, h a ∈ Icc (1 : ℝ) 2) →
        ‖softFiniteSecondCoefficient s (softRadiusZeroSource hR M w h) i j‖ ≤ C :=
  soft_radius_continuous_coefficient_control hR s M hw _
    (soft_finite_coefficient_continuous s i j).2

end UV.WilsonSoft
