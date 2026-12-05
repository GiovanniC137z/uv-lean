import UV.RawDiracMagneticTrace
import UV.RevisionBoundaryDensity
import UV.VerifyVisitConnectedJet
import Mathlib.Probability.Distributions.Gaussian.Real

/-! One normal line over a Euclidean sector-plane. Two half-time heat
transitions start and end at zero and a positive measure records the
midpoint. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology Interval

namespace UV.RevisionBoundary

/-- The free normal heat flow at time `t/2` has displacement variance `t`. -/
theorem half_time_heat_character {t : ℝ} (ht : 0 < t) (k : ℝ) :
    charFun (gaussianReal 0 t.toNNReal) k = (exp (-(t/2)*k^2) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast
  rw [Real.coe_toNNReal t ht.le]
  ring

def midpointReturn (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ y, gaussianPDFReal 0 t.toNNReal y * gaussianPDFReal y t.toNNReal 0 ∂μ

private theorem leg_product {t : ℝ} (ht : 0 < t) (y : ℝ) :
    gaussianPDFReal 0 t.toNNReal y * gaussianPDFReal y t.toNNReal 0 =
      1/(2*π*t) * exp (-y^2/t) := by
  simp only [gaussianPDFReal, Real.coe_toNNReal t ht.le, sub_zero, zero_sub, neg_sq]
  calc
    _ = ((sqrt (2*π*t))^2)⁻¹ * exp (-y^2/(2*t) + -y^2/(2*t)) := by rw [exp_add]; ring
    _ = _ := by rw [sq_sqrt (by positivity), show -y^2/(2*t) + -y^2/(2*t) = -y^2/t by ring, one_div]

theorem midpoint_return_value (μ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    midpointReturn μ t = 1/(2*π*t) * ∫ y, exp (-y^2/t) ∂μ := by
  rw [midpointReturn]
  simp_rw [leg_product ht]
  exact integral_const_mul _ _

/-- The opposite transports of a constant real normal connection cancel
on the closed return, prior to the normal midpoint integration. -/
theorem transported_leg_product {t : ℝ} (ht : 0 < t) (v y : ℝ) :
    (Complex.exp (Complex.I * (v*y : ℝ)) * (gaussianPDFReal 0 t.toNNReal y : ℂ)) *
      (Complex.exp (-(Complex.I * (v*y : ℝ))) * (gaussianPDFReal y t.toNNReal 0 : ℂ)) =
        ((1/(2*π*t) * exp (-y^2/t) : ℝ) : ℂ) := by
  rw [← leg_product ht]
  push_cast
  rw [mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

private theorem return_over_time (μ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    midpointReturn μ t / t = 1/(2*π) * ∫ y, returnIntegrand y t ∂μ := by
  rw [midpoint_return_value μ ht]
  simp_rw [returnIntegrand, integral_div]
  ring

private theorem return_integrableAtTime (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Integrable (fun y => returnIntegrand y t) μ := by
  apply (integrable_const (1/t^2 : ℝ)).mono' (by unfold returnIntegrand; fun_prop)
  filter_upwards with y
  dsimp [returnIntegrand]
  rw [abs_of_nonneg (div_nonneg (exp_nonneg _) (sq_nonneg _))]
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.le)) (sq_nonneg _)

private theorem return_over_time_extended (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (midpointReturn μ t / t) =
      ENNReal.ofReal (1/(2*π)) * ∫⁻ y, ENNReal.ofReal (returnIntegrand y t) ∂μ := by
  rw [return_over_time μ ht, ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal (return_integrableAtTime μ ht)]
  exact Eventually.of_forall fun _ => div_nonneg (exp_nonneg _) (sq_nonneg _)

/-- The cutoff cost, with both heat legs retained, integrates the explicit
single-displacement cutoff against the original midpoint measure. -/
theorem midpoint_cutoff_cost (μ : Measure ℝ) [IsFiniteMeasure μ] {δ T : ℝ}
    (hδ : 0 < δ) (hT : δ ≤ T) :
    (∫⁻ t in Ioc δ T, ENNReal.ofReal (midpointReturn μ t/t)) =
      ∫⁻ y, ENNReal.ofReal (UV.VerifyVisitConnectedJet.visitCutoff δ T y) ∂μ := by
  have hM : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (returnIntegrand p.2 p.1)) := by
    unfold returnIntegrand; fun_prop
  calc
    _ = ENNReal.ofReal (1/(2*π)) * ∫⁻ y, (∫⁻ t in Ioc δ T, ENNReal.ofReal (returnIntegrand y t)) ∂μ := by
      rw [← lintegral_lintegral_swap hM.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => return_over_time_extended μ (hδ.trans ht.1)
    _ = _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      obtain ⟨hi, he⟩ := UV.VerifyVisitConnectedJet.visit_cutoff_exact hδ hT y
      rw [he, ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hi]
      exact Eventually.of_forall fun _ => div_nonneg (exp_nonneg _) (sq_nonneg _)

/-- Finiteness of the actual two-leg plus zero-visit cost, with the same
mass and positive-normal measure throughout. -/
theorem midpoint_magnetic_criterion (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℝ)
    {T : ℝ} (hT : 0 < T) (c : ℝ) (hc : 0 ≤ c) :
    (∫⁻ t in Ioc 0 T, ENNReal.ofReal ((c + midpointReturn μ t)*exp (-t*m^2)/t)) ≠ ⊤ ↔
      c = 0 ∧ μ {0} = 0 ∧ IntegrableOn (fun y : ℝ => 1/y^2) (Icc (-1) 1) μ := by
  have he : (∫⁻ t in Ioc 0 T, ENNReal.ofReal ((c + midpointReturn μ t)*exp (-t*m^2)/t)) =
      zeroVisitCost m T (ENNReal.ofReal c) + massWeightedNormalReturn m T μ := by
    unfold zeroVisitCost massWeightedNormalReturn
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (by fun_prop)]
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hN : 0 ≤ midpointReturn μ t / t := by
      rw [return_over_time μ ht.1]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ => div_nonneg (exp_nonneg _) (sq_nonneg _))
    dsimp only
    rw [show (c + midpointReturn μ t)*exp (-t*m^2)/t =
        c*(exp (-(m^2)*t)/t) + exp (-(m^2)*t)*(midpointReturn μ t/t) by ring_nf,
      ENNReal.ofReal_add (mul_nonneg hc (div_nonneg (exp_nonneg _) ht.1.le)) (mul_nonneg (exp_nonneg _) hN),
      ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (exp_nonneg _), return_over_time_extended μ ht.1]
    ac_rfl
  rw [he, marked_and_zero_visit_finiteness m hT, ENNReal.ofReal_eq_zero, show c ≤ 0 ↔ c = 0 from ⟨fun h => le_antisymm h hc, fun h => h.le⟩]

private theorem midpoint_measurable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (midpointReturn μ) := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      gaussianPDFReal 0 z.1.toNNReal z.2 * gaussianPDFReal z.2 z.1.toNNReal 0) := by
    unfold gaussianPDFReal; fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

private theorem midpoint_bounds (μ : Measure ℝ) [IsFiniteMeasure μ] {δ t : ℝ}
    (hδ : 0 < δ) (ht : δ ≤ t) :
    0 ≤ midpointReturn μ t ∧ midpointReturn μ t ≤ (1/(2*π*δ)) * μ.real univ := by
  have ht0 := hδ.trans_le ht
  rw [midpoint_return_value μ ht0]
  have hm (y : ℝ) : exp (-y^2/t) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht0.le)
  have hi : Integrable (fun y : ℝ => exp (-y^2/t)) μ :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) <|
      Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (exp_nonneg _)]; exact hm y
  have hI : (∫ y, exp (-y^2/t) ∂μ) ≤ μ.real univ := by
    simpa using integral_mono hi (integrable_const (1:ℝ)) hm
  refine ⟨mul_nonneg (by positivity) (integral_nonneg fun _ => exp_nonneg _), ?_⟩
  exact mul_le_mul (one_div_le_one_div_of_le (by positivity) (by gcongr)) hI
    (integral_nonneg fun _ => exp_nonneg _) (by positivity)

private theorem proper_time_bound {z b c t δ : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hzb : z ≤ b) (hδ : 0 < δ) (ht : δ ≤ t) (m : ℝ) :
    ‖(c+z) * (exp (-t*m^2)/t)‖ ≤ (c+b)/δ := by
  have ht0 := hδ.trans_le ht
  have hE := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0.le) (sq_nonneg m))
  rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg hc hz) (div_nonneg (exp_nonneg _) ht0.le)),
    div_eq_mul_one_div (c+b) δ]
  exact mul_le_mul (add_le_add_left hzb c) (div_le_div₀ zero_le_one hE hδ ht)
    (div_nonneg (exp_nonneg _) ht0.le) (add_nonneg hc (hz.trans hzb))

private theorem weighted_midpoint_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {c : ℝ} (hc : 0 ≤ c) (m : ℝ) {δ T : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t => (c + midpointReturn μ t) * (exp (-t*m^2)/t)) (Ioc δ T) := by
  have hm : Measurable (fun t : ℝ => (c + midpointReturn μ t) * (exp (-t*m^2)/t)) :=
    (measurable_const.add (midpoint_measurable μ)).mul (by fun_prop)
  let b := 1/(2*π*δ)*μ.real univ
  have hi : IntegrableOn (fun _ : ℝ => (c+b)/δ) (Ioc δ T) := integrableOn_const (by simp)
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨hz,hb⟩ := midpoint_bounds μ hδ ht.1.le
  exact proper_time_bound hc hz hb hδ ht.1.le m


open UV.RootMagneticLandauTransform UV.RootMagneticLocalTrace

/-- Quadratic magnetic response of the local four-spinor heat trace with
the normal midpoint observable and the direct-sum zero-visit weight. -/
theorem midpoint_dirac_response (μ : Measure ℝ) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c)
    (e m : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hT : δ < T) (S : Set (ℝ × Transverse))
    (hS : MeasurableSet S) (hfin : spatialMeasure S ≠ ⊤) (hvol : spatialMeasure.real S ≠ 0) :
    Tendsto (fun B => (∫ t in δ..T, (c + midpointReturn μ t) *
      UV.RawDirac.relativeHeat (e*B) m t S hS / (2*t)) / B^2) (𝓝[≠] (0:ℝ))
      (𝓝 (e^2/(24*π^2) * ∫ t in δ..T, (c + midpointReturn μ t) * (exp (-t*m^2)/t))) := by
  let w := fun t => c + midpointReturn μ t
  have hw := weighted_midpoint_integrable (T:=T) μ hc m hδ
  have he (B : ℝ) : (∫ t in δ..T, w t * UV.RawDirac.relativeHeat (e*B) m t S hS / (2*t)) =
      UV.RawDirac.weightedAction w m δ T (e*B) := by
    rw [UV.RawDirac.weightedAction, intervalIntegral.integral_of_le hT.le, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [UV.RawDirac.relativeHeat_value _ _ (hδ.trans ht.1) S hS hfin hvol]
    ring
  simpa only [← he] using UV.RawDirac.weighted_raw_log w e m hδ hT hw

open UV.RootMagnetic UV.RootMagneticActualResponse UV.RootMagneticFreeGraph

/-- After cancellation of the normal parallel transports the two-leg weight
multiplies the actual charged vector and ghost heat traces. The global minus
sign is the proper-time convention of the gauge-root action. -/
theorem midpoint_gauge_root_response (μ : Measure ℝ) [IsFiniteMeasure μ]
    {δ T : ℝ} (hδ : 0 < δ) (hT : δ < T) (S : Set (ℝ × Transverse))
    (hS : MeasurableSet S) (hfin : spatialMeasure S ≠ ⊤) (hvol : spatialMeasure.real S ≠ 0)
    (W : Set FourSpace) (hW : MeasurableSet W) (hWfin : volume W ≠ ⊤)
    (hWvol : (volume : Measure FourSpace).real W ≠ 0) :
    Tendsto (fun b => (∫ t in δ..T, -(midpointReturn μ t) * actualRootPairHeat b 0 t S hS W hW/t)/b^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-(7/(2*(4*π)^2)) * ∫ t in δ..T, midpointReturn μ t/t)) := by
  have hm : Measurable heatBracket := by
    unfold heatBracket
    apply Measurable.ite (measurableSet_singleton 0) measurable_const
    unfold rootSpinGhostTrace
    fun_prop
  have hi : IntegrableOn (fun t => midpointReturn μ t/t) (Ioc δ T) := by
    simpa only [zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, exp_zero, mul_one_div] using
      weighted_midpoint_integrable (T:=T) μ (c:=0) le_rfl 0 hδ
  have H := (UV.RawDirac.weighted_quadratic_integral hm root_heat_quadratic_coefficient hδ hi).const_mul
    (-(1/(4*π)^2))
  rw [intervalIntegral.integral_of_le hT.le]
  rw [show -(1/(4*π)^2) * ((7/2) * (∫ t in Ioc δ T, midpointReturn μ t/t)) =
      -(7/(2*(4*π)^2)) * (∫ t in Ioc δ T, midpointReturn μ t/t) by ring] at H
  apply H.congr
  intro b
  rw [intervalIntegral.integral_of_le hT.le]
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [actual_root_pair_heat_formula _ _ (hδ.trans ht.1) S hS hfin hvol W hW hWfin hWvol]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, exp_zero]
  ring

end UV.RevisionBoundary
