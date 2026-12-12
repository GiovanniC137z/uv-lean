import UV.LockedGraphRouting
import UV.AdditionalEndpointMeasure
import UV.SelectedTail

/-! Sharpness is a one-line assertion. It does not require, or imply,
necessity of a selected-line budget for the complete graph. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal
namespace UV.SectorPlane

theorem massive_line_threshold (ρ : Measure ℝ) [IsFiniteMeasure ρ] {a d : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (m : ℝ) :
    Integrable (fun q : LoopMomentum => ‖q‖^d * selectedLine ρ a m q) ↔
      inverseMoment ρ (1 + d / 2) < ⊤ := by
  refine ⟨fun hi => (massless_selectedLine_integrable_iff ρ ha hd).mp ?_,
    fun h => selectedLine_weight_integrable ρ ha hd h m⟩
  let B := (ρ (Ioi 0)).toReal
  have hb : 0 ≤ B := ENNReal.toReal_nonneg
  have hg := (massless_gaussian_integrable hd (by norm_num : (0:ℝ)<1)).mul_const
    (exp (m^2) * B)
  refine ((hi.const_mul 2).add hg).mono'
    (((continuous_norm.rpow_const fun _ => Or.inr hd).measurable.mul
      (selectedLine_measurable ρ a 0)).aestronglyMeasurable) ?_
  filter_upwards [massless_selectedLine_ae ρ a d] with q he
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (selectedLine_nonneg ρ a 0 q))]
  rcases le_total (m^2) (‖q‖^2) with hq | hq
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [show 2 * (‖q‖ ^ d * selectedLine ρ a m q) =
      ‖q‖^d * (2 * selectedLine ρ a m q) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold selectedLine
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    by_cases hz : ‖q‖ = 0
    · simp [hz]; positivity
    have hpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    rw [←mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq
      (ENNReal.toReal_nonneg : 0 ≤ (positiveLaplace ρ (a^2*‖q‖^2)).toReal)]
  · refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num)
      (mul_nonneg (by positivity) (selectedLine_nonneg _ _ _ _))) ?_
    rw [he, mul_assoc, ←mul_assoc (exp _), ←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hl : (positiveLaplace ρ (a^2*‖q‖^2)).toReal ≤ B :=
      ENNReal.toReal_mono (measure_ne_top ρ _) (positiveLaplace_le_mass ρ (by positivity))
    exact hl.trans (le_mul_of_one_le_left hb (Real.one_le_exp_iff.mpr (by linarith)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (diamond : Plane E)

def Plane.momentDensity (ρ : Measure ℝ) (a m d : ℝ) (q : LoopMomentum) :=
  ‖q‖^d * laplace ρ (a^2 * diamond.lineSquare q) / (diamond.lineSquare q + m^2)

theorem Plane.moment_iff (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hn : ρ (Iio 0) = 0) (hz : ρ {0} = 0) {a d : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (m : ℝ) :
    Integrable (diamond.momentDensity ρ a m d) ↔ inverseMoment ρ (1+d/2) < ⊤ := by
  rw [← massive_line_threshold ρ ha hd m]
  have h : diamond.momentDensity ρ a m d = fun q => ‖q‖^d * selectedLine ρ a m q := by
    funext q
    rw [Plane.momentDensity, Plane.lineSquare_norm, selectedLine,
      positiveLaplace_toReal_eq_laplace ρ hn hz (by positivity), mul_div_assoc]
  rw [h]

theorem Plane.endpoint_exact (m : ℝ) {a D d : ℝ}
    (ha : 0 < a) (hD : 0 ≤ D) (hd : 0 ≤ d) :
    Integrable (diamond.momentDensity (endpointLogMeasure (1+D/2)) a m d) ↔ d ≤ D := by
  let r := 1+D/2
  letI := endpointLogMeasure_finite (show 0 ≤ r by positivity)
  have hn : endpointLogMeasure r (Iio 0) = 0 := by
    apply measure_mono_null (show Iio (0:ℝ) ⊆ (Ioo 0 (exp (-1)))ᶜ from
      fun _ hx ht => (not_lt_of_ge ht.1.le) hx)
    exact ae_iff.mp (endpointLogMeasure_ae_support _)
  rw [diamond.moment_iff _ hn (endpointLogMeasure_no_atom _ _) ha hd m]
  constructor
  · intro h
    by_contra! hlt
    have he := endpointLogMeasure_higher_moment (r := r) (δ := (d-D)/2) (by linarith)
    rw [show r+(d-D)/2 = 1+d/2 by unfold r; ring] at he
    exact h.ne he
  · intro h
    exact inverseMoment_lower_order_finite _ (by linarith) (show 1+d/2 ≤ r by unfold r; linarith)
      (by rw [endpointLogMeasure_endpoint_moment]; simp)

end UV.SectorPlane
