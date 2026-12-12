import UV.RevisionJointHeatSelector
import UV.CoordinateHeatCovariance

/-! Conditional one-line cost and the zero-winding coincidence obstruction.
The divergence is an extended nonnegative integral, since the ordinary
Bochner integral is set to zero outside its integrability domain. -/
noncomputable section
namespace UV.RevisionJointHeat
open MeasureTheory Set Real
open scoped ENNReal

open private dirac_selected_line dirac_inverse_moment dirac_line_budget from UV.RevisionJointHeat

theorem heat_line_exact {d t : ℝ} (hd : 0≤d) (ht : 0<t) (m : ℝ) :
    Integrable (fun q : LoopMomentum => ‖q‖^d*heatLine t m q) ∧
    (∫ q : LoopMomentum, ‖q‖^d*heatLine t m q) ≤ gaussianBudget d t ∧
    (∫ q : LoopMomentum, ‖q‖^d*heatLine t 0 q) = gaussianBudget d t := by
  have h : inverseMoment (Measure.dirac t) (1+d/2) < ⊤ := by
    rw [dirac_inverse_moment ht]
    exact ENNReal.ofReal_lt_top
  simp_rw [←dirac_selected_line ht,←dirac_line_budget ht]
  exact ⟨selectedLine_weight_integrable _ zero_lt_one hd h m,selectedLine_integral_le _ zero_lt_one hd h m,
    massless_selectedLine_integral _ zero_lt_one hd h⟩

def coincidence (r : ℝ) : ℝ := (measureCoordinateCovariance (oqedMeasure 0) (2*r) 0 0).re

theorem coincidence_value {r : ℝ} (hr : 0<r) :
    coincidence r = 1/(32*π^2*r^2) := by
  rw [coincidence,stable_half_massless_coincidence (by positivity : 0<2*r),Complex.ofReal_re]
  ring

theorem half_selector_divergence {A : ℝ} (ha : 0<A) :
    (∫⁻ r, ENNReal.ofReal (coincidence r) ∂selectorLaw A 0 (1/2)) = ⊤ := by
  let μ := selectorLaw A 0 (1/2)
  have support : ∀ᵐ r ∂μ, 0<r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  let C := 32*π^2
  have hC : 0<C := by unfold C; positivity
  have neq : ¬Integrable (fun r => r^(-(2:ℝ))) μ := by
    rw [show μ=selectorLaw A 0 (1/2) from rfl,selectorLaw_zero_inverseMoment_iff ha (by norm_num)]
    norm_num
  let f := fun r : ℝ => 1/(C*r^2)
  have eq : coincidence =ᵐ[μ] f := support.mono fun _ hr => coincidence_value hr
  change (∫⁻ r, ENNReal.ofReal (coincidence r) ∂μ) = ⊤
  rw [lintegral_congr_ae (show (fun r => ENNReal.ofReal (coincidence r)) =ᵐ[μ]
    (fun r => ENNReal.ofReal (f r)) from eq.mono (fun _ h => congrArg _ h))]
  by_contra h
  have hi : Integrable f μ := by
    refine ⟨(show Measurable f by unfold f; fun_prop).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun r => by change 0≤f r; unfold f; positivity))]
    exact lt_top_iff_ne_top.mpr h
  apply neq
  apply (hi.const_mul C).congr
  filter_upwards [support] with r hr
  rw [Real.rpow_neg hr.le,Real.rpow_two]
  unfold f
  field_simp

end UV.RevisionJointHeat
