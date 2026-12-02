import UV.ScaledScalarParameters
import UV.PowerKernelMeasure
import UV.GlobalConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import UV.WeightedQuadraticCompletion
import Mathlib.LinearAlgebra.Matrix.Notation
import UV.MassiveNeighbourhood
import UV.AdditionalEndpointMeasure
import UV.SchwingerParameterIntegral

/-! Exact formula closures identified in the complete early unnumbered-display
audit: arbitrary heat-law scaling, the power/Gamma selected-line moment,
truncated radial powers, the sunset determinant counterexample, and the
literal quantitative moment and proper-time bounds. -/

noncomputable section
open MeasureTheory Set Real Filter Metric Matrix
open scoped ENNReal Topology BigOperators

namespace UV

/-! HeatLawDilation: literal source-display closure. -/
theorem inverseMoment_positive_dilation (ρ : Measure ℝ) {c : ℝ}
    (hc : 0 < c) (r : ℝ) :
    inverseMoment (Measure.map (fun τ : ℝ => c * τ) ρ) r =
      ENNReal.ofReal (c ^ (-r)) * inverseMoment ρ r := by
  have hscale : Measurable (fun τ : ℝ => c * τ) := by fun_prop
  have hpower : Measurable (fun τ : ℝ => ENNReal.ofReal (τ ^ (-r))) := by fun_prop
  have hpre : (fun τ : ℝ => c * τ) ⁻¹' Ioi (0 : ℝ) = Ioi 0 := by
    ext τ
    simp only [mem_preimage, mem_Ioi]
    exact mul_pos_iff_of_pos_left hc
  unfold inverseMoment
  rw [setLIntegral_map measurableSet_Ioi hpower hscale, hpre]
  calc
    _ = ∫⁻ τ : ℝ in Ioi 0,
        ENNReal.ofReal (c ^ (-r)) * ENNReal.ofReal (τ ^ (-r)) ∂ρ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro τ hτ
      dsimp only
      rw [Real.mul_rpow hc.le hτ.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg hc.le (-r))]
    _ = _ := lintegral_const_mul _ hpower

theorem scaledPositiveHeatLaw_inverseMoment (ρ : Measure ℝ) {a : ℝ}
    (ha : 0 < a) (r : ℝ) :
    inverseMoment (scaledPositiveHeatLaw a ρ) r =
      ENNReal.ofReal (a ^ (-2 * r)) * inverseMoment ρ r := by
  rw [scaledPositiveHeatLaw, inverseMoment_positive_dilation ρ (sq_pos_of_pos ha)]
  congr 2
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
  congr 1
  ring

theorem scaledPositiveHeatLaw_inverseMoment_finite_iff (ρ : Measure ℝ)
    {a r : ℝ} (ha : 0 < a) :
    inverseMoment (scaledPositiveHeatLaw a ρ) r < ⊤ ↔ inverseMoment ρ r < ⊤ := by
  rw [scaledPositiveHeatLaw_inverseMoment ρ ha]
  have hc : ENNReal.ofReal (a ^ (-2 * r)) ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos ha _)
  constructor
  · intro h
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne hc
  · intro h
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-! PowerSelectedLineMoment: literal source-display closure. -/
theorem powerKernelMeasure_ae_positive (b ν : ℝ) :
    ∀ᵐ τ ∂powerKernelMeasure b ν, 0 < τ := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Ioi)

theorem powerKernelMeasure_no_negative (b ν : ℝ) :
    powerKernelMeasure b ν (Iio 0) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [powerKernelMeasure_ae_positive b ν] with τ hτ
  exact not_lt_of_ge hτ.le

theorem power_selectedLine_eq_profile {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν)
    (a : ℝ) (q : LoopMomentum) :
    selectedLine (powerKernelMeasure b ν) a 0 q =
      (1 + a ^ 2 * ‖q‖ ^ 2 / b) ^ (-ν) / ‖q‖ ^ 2 := by
  letI := powerKernelMeasure_probability hb hν
  unfold selectedLine
  rw [positiveLaplace_toReal_eq_laplace _ (powerKernelMeasure_no_negative b ν)
    (powerKernelMeasure_no_atom b ν 0) (by positivity),
    powerKernel_laplace hb hν (by positivity)]
  simp

theorem power_selected_line_integrable_iff {a b ν d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (hd : 0 ≤ d) :
    Integrable (fun q : LoopMomentum =>
      ‖q‖ ^ d * (1 + a ^ 2 * ‖q‖ ^ 2 / b) ^ (-ν) / ‖q‖ ^ 2) ↔
        1 + d / 2 < ν := by
  letI := powerKernelMeasure_probability hb hν
  have h := massless_selectedLine_integrable_iff (powerKernelMeasure b ν) ha hd
  simp_rw [power_selectedLine_eq_profile hb hν, ← mul_div_assoc] at h
  exact h.trans (powerKernel_inverseMoment_finite_iff hb hν)

theorem power_selected_line_massless_integral {a b ν d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hν : 1 + d / 2 < ν) :
    (∫ q : LoopMomentum,
      ‖q‖ ^ d * (1 + a ^ 2 * ‖q‖ ^ 2 / b) ^ (-ν) / ‖q‖ ^ 2) =
      (π ^ 2 * Gamma (1 + d / 2) * b ^ (1 + d / 2) / a ^ (2 + d)) *
        (Gamma (ν - 1 - d / 2) / Gamma ν) := by
  have hν0 : 0 < ν := by linarith
  have hgap : 0 < ν - (1 + d / 2) := sub_pos.mpr hν
  letI := powerKernelMeasure_probability hb hν0
  have hM := (powerKernel_inverseMoment_finite_iff hb hν0).mpr hν
  have h := massless_selectedLine_integral (powerKernelMeasure b ν) ha hd hM
  simp_rw [power_selectedLine_eq_profile hb hν0, ← mul_div_assoc] at h
  rw [h, powerKernel_inverseMoment hb hν0 hν,
    ENNReal.toReal_ofReal (by positivity),
    show -2 - d = -(2 + d) by ring, Real.rpow_neg ha.le,
    show ν - (1 + d / 2) = ν - 1 - d / 2 by ring]
  ring

theorem power_selected_line_massless_diverges {a b ν d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν) (hd : 0 ≤ d)
    (hcrit : ν ≤ 1 + d / 2) :
    (∫⁻ q : LoopMomentum, ENNReal.ofReal
      (‖q‖ ^ d * (1 + a ^ 2 * ‖q‖ ^ 2 / b) ^ (-ν) / ‖q‖ ^ 2)) = ⊤ := by
  letI := powerKernelMeasure_probability hb hν
  have h := massless_selectedLine_lintegral (powerKernelMeasure b ν) ha hd
  simp_rw [power_selectedLine_eq_profile hb hν, ← mul_div_assoc] at h
  rw [h, powerKernel_inverseMoment_infinite hb hν hcrit]
  apply ENNReal.mul_top
  exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

/-! TruncatedRadialIntegral: literal source-display closure. -/
theorem truncated_radial_power_integrable {d R : ℝ} (hd : 0 ≤ d) (hR : 0 < R) :
    IntegrableOn (fun q : LoopMomentum => ‖q‖ ^ (d - 2)) (ball 0 R) := by
  have hi := ((massless_gaussian_integrable hd (by norm_num : (0 : ℝ) < 1)).const_mul
    (Real.exp (R ^ 2))).integrableOn (s := ball (0 : LoopMomentum) R)
  apply hi.mono' (measurable_norm.pow_const (d - 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
  have hqn : ‖q‖ < R := by simpa only [mem_ball, dist_zero_right] using hq
  have hs : ‖q‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg q) hR.le).mpr hqn.le
  have he : 1 ≤ Real.exp (R ^ 2) * Real.exp (-1 * ‖q‖ ^ 2) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg q) _)]
  have hp := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (norm_nonneg q) (d - 2))
  nlinarith

theorem truncated_radial_power_integral {d R : ℝ} (hd : 0 ≤ d) (hR : 0 < R) :
    (∫ q : LoopMomentum in ball 0 R, ‖q‖ ^ (d - 2)) =
      (2 * π ^ 2 / (d + 2)) * R ^ (d + 2) := by
  classical
  rw [← integral_indicator measurableSet_ball]
  have hf : (ball (0 : LoopMomentum) R).indicator (fun q => ‖q‖ ^ (d - 2)) =
      fun q => (Iio R).indicator (fun r : ℝ => r ^ (d - 2)) ‖q‖ := by
    funext q
    simp only [Set.indicator_apply, mem_ball, dist_zero_right, mem_Iio]
  rw [hf, integral_fun_norm_addHaar (E := LoopMomentum) volume]
  have hball : volume.real (ball (0 : LoopMomentum) 1) = π ^ 2 / 2 := by
    rw [measureReal_def, EuclideanSpace.volume_ball]
    norm_num [Real.Gamma_nat_eq_factorial, Real.sq_sqrt Real.pi_nonneg]
    rw [ENNReal.toReal_ofReal (by positivity)]
    congr 1
    nlinarith [Real.sq_sqrt Real.pi_nonneg]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub,
    nsmul_eq_mul, smul_eq_mul]
  rw [hball]
  have hrad : (∫ r : ℝ in Ioi 0,
      r ^ 3 * (Iio R).indicator (fun r : ℝ => r ^ (d - 2)) r) =
      ∫ r : ℝ in Ioo 0 R, r ^ (d + 1) := by
    calc
      _ = ∫ r : ℝ in Ioi 0, (Iio R).indicator (fun r : ℝ => r ^ (d + 1)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        by_cases hlt : r < R
        · simp only [Set.indicator_of_mem (s := Iio R) hlt]
          rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]
          congr 1
          norm_num
          ring
        · simp only [Set.indicator_of_notMem (s := Iio R) hlt, mul_zero]
      _ = _ := by
        rw [setIntegral_indicator measurableSet_Iio]
        congr 1
  rw [hrad, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith : -1 < d + 1)),
    show d + 1 + 1 = d + 2 by ring,
    Real.zero_rpow (by linarith : d + 2 ≠ 0)]
  ring

theorem truncated_radial_power_integral_tendsto {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun R : ℝ => ∫ q : LoopMomentum in ball 0 R, ‖q‖ ^ (d - 2))
      atTop atTop := by
  have hc : 0 < 2 * π ^ 2 / (d + 2) := by positivity
  have ht := (tendsto_rpow_atTop (by linarith : 0 < d + 2)).const_mul_atTop hc
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (truncated_radial_power_integral hd hR).symm

/-! SunsetDeterminantCounterexample: literal source-display closure. -/
def sunsetRouting : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]

theorem sunsetRouting_injective : Function.Injective sunsetRouting.mulVec := by
  intro x y h
  ext i
  fin_cases i
  · have he := congrFun h 0
    simpa [sunsetRouting, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using he
  · have he := congrFun h 1
    simpa [sunsetRouting, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using he

theorem sunset_weighted_gram_determinant (w : Fin 3 → ℝ) :
    (sunsetRouting.transpose * Matrix.diagonal w * sunsetRouting).det =
      w 0 * w 1 + w 0 * w 2 + w 1 * w 2 := by
  simp [Matrix.det_fin_two, Matrix.mul_apply, sunsetRouting, Fin.sum_univ_succ]
  ring

theorem sunset_small_width_counterexample {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧
      (sunsetRouting.transpose * Matrix.diagonal ![1, δ, δ] * sunsetRouting).det <
        c * (1 + δ + δ) ^ 2 := by
  let δ := min (1 : ℝ) (c / 4)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδc : δ ≤ c / 4 := min_le_right _ _
  have hs : δ ^ 2 ≤ δ := by nlinarith
  have hsum : 1 ≤ (1 + δ + δ) ^ 2 := by nlinarith
  have hc' : c ≤ c * (1 + δ + δ) ^ 2 :=
    le_mul_of_one_le_right hc.le hsum
  refine ⟨δ, hδ, ?_⟩
  rw [sunset_weighted_gram_determinant]
  change 1 * δ + 1 * δ + δ * δ < c * (1 + δ + δ) ^ 2
  nlinarith

theorem sunset_no_uniform_sum_width_bound :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ w : Fin 3 → ℝ, (∀ i, 0 < w i) →
      c * (∑ i, w i) ^ 2 ≤
        (sunsetRouting.transpose * Matrix.diagonal w * sunsetRouting).det := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨δ, hδ, hlt⟩ := sunset_small_width_counterexample hc
  have hp : ∀ i : Fin 3, 0 < (![1, δ, δ] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> simp [hδ]
  have hle := hbound ![1, δ, δ] hp
  have hsum : (∑ i : Fin 3, (![1, δ, δ] : Fin 3 → ℝ) i) = 1 + δ + δ := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [hsum] at hle
  exact (not_lt_of_ge hle) hlt

/-! EarlyQuantitativeBounds: literal source-display closure. -/
theorem endpointLogMeasure_exponential_bound {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam) :
    (∫ τ : ℝ, Real.exp (lam * τ) ∂endpointLogMeasure r) ≤
      Real.exp (lam / Real.exp 1) *
        (endpointLogMeasure r (Ioo 0 (Real.exp (-1)))).toReal := by
  letI := endpointLogMeasure_finite hr
  have hrestrict : (endpointLogMeasure r).restrict (Ioo 0 (Real.exp (-1))) =
      endpointLogMeasure r :=
    Measure.restrict_eq_self_of_ae_mem (endpointLogMeasure_ae_support r)
  have hmass : (endpointLogMeasure r).real univ =
      (endpointLogMeasure r (Ioo 0 (Real.exp (-1)))).toReal := by
    change (endpointLogMeasure r univ).toReal = _
    nth_rw 1 [← hrestrict]
    simp
  have he : lam * Real.exp (-1) = lam / Real.exp 1 := by
    rw [Real.exp_neg, div_eq_mul_inv]
  calc
    _ ≤ ∫ _τ : ℝ, Real.exp (lam * Real.exp (-1)) ∂endpointLogMeasure r := by
      apply integral_mono_ae (endpointLogMeasure_exponential_integrable hr lam)
        (integrable_const _)
      filter_upwards [endpointLogMeasure_ae_support r] with τ hτ
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le hlam)
    _ = _ := by
      rw [integral_const, smul_eq_mul, hmass, he]
      ring

theorem massiveTilt_inverseMoment_tail_bound (ρ : Measure ℝ) {lam r : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) :
    inverseMoment (massiveTilt ρ lam) r ≤
      ENNReal.ofReal (Real.exp lam) * inverseMoment ρ r +
        ∫⁻ τ : ℝ in Ioi 1, ENNReal.ofReal (Real.exp (lam * τ)) ∂ρ := by
  have hm : Measurable (fun τ : ℝ => ENNReal.ofReal (Real.exp (lam * τ))) := by fun_prop
  have hp : Measurable (fun τ : ℝ => ENNReal.ofReal (τ ^ (-r))) := by fun_prop
  unfold inverseMoment massiveTilt
  rw [restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ hm hp]
  calc
    _ ≤ ∫⁻ τ : ℝ in Ioi 0, ENNReal.ofReal (Real.exp lam) *
        ENNReal.ofReal (τ ^ (-r)) +
          (Ioi 1).indicator (fun τ : ℝ => ENNReal.ofReal (Real.exp (lam * τ))) τ ∂ρ := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro τ _hτ
      dsimp only [Pi.mul_apply]
      by_cases ht : τ ≤ 1
      · rw [Set.indicator_of_notMem (s := Ioi (1 : ℝ)) (not_lt_of_ge ht), add_zero]
        apply mul_le_mul_right'
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        nlinarith
      · rw [Set.indicator_of_mem (s := Ioi (1 : ℝ)) (lt_of_not_ge ht)]
        have hp1 : ENNReal.ofReal (τ ^ (-r)) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (lt_of_not_ge ht))
              (neg_nonpos.mpr hr))
        calc
          _ ≤ ENNReal.ofReal (Real.exp (lam * τ)) := by
            simpa only [mul_one] using mul_le_mul_left' hp1
              (ENNReal.ofReal (Real.exp (lam * τ)))
          _ ≤ _ := le_add_left le_rfl
    _ = _ := by
      rw [lintegral_add_left (measurable_const.mul hp), lintegral_const_mul _ hp,
        setLIntegral_indicator measurableSet_Ioi]
      have hset : Ioi (1 : ℝ) ∩ Ioi 0 = Ioi 1 := by
        ext τ
        simp only [mem_inter_iff, mem_Ioi]
        constructor
        · exact And.left
        · intro hτ; exact ⟨hτ, lt_trans zero_lt_one hτ⟩
      rw [hset]

theorem massiveTilt_inverseMoment_tail_finite (ρ : Measure ℝ) {lam r : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hM : inverseMoment ρ r < ⊤)
    (htail : (∫⁻ τ : ℝ in Ioi 1, ENNReal.ofReal (Real.exp (lam * τ)) ∂ρ) < ⊤) :
    inverseMoment (massiveTilt ρ lam) r < ⊤ :=
  lt_of_le_of_lt (massiveTilt_inverseMoment_tail_bound ρ hlam hr)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM, htail⟩)

theorem proper_time_inverse_square_pointwise {κ α : ℝ}
    (hκ : 0 < κ) (hα : 0 < α) (m : ℝ) :
    Real.exp (-α * m ^ 2) / (α + κ) ^ 2 ≤ (α + κ) ^ (-(2 : ℝ)) := by
  rw [Real.rpow_neg (by positivity : 0 ≤ α + κ), Real.rpow_two]
  have he : Real.exp (-α * m ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
      (sq_nonneg m))
  simpa only [one_div] using div_le_div_of_nonneg_right he (sq_nonneg (α + κ))

theorem proper_time_inverse_square_integrable {κ : ℝ} (hκ : 0 < κ) (m : ℝ) :
    IntegrableOn (fun α : ℝ => Real.exp (-α * m ^ 2) / (α + κ) ^ 2) (Ioi 0) := by
  have hm : Measurable (fun α : ℝ => Real.exp (-α * m ^ 2) / (α + κ) ^ 2) := by fun_prop
  apply (shifted_rpow_Ioi_integrable (by norm_num : (1 : ℝ) < 2) hκ).mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
  rw [Real.norm_of_nonneg (by positivity)]
  exact proper_time_inverse_square_pointwise hκ hα m

theorem proper_time_inverse_square_bound {κ : ℝ} (hκ : 0 < κ) (m : ℝ) :
    (∫ α : ℝ in Ioi 0, Real.exp (-α * m ^ 2) / (α + κ) ^ 2) ≤ 1 / κ := by
  calc
    _ ≤ ∫ α : ℝ in Ioi 0, (α + κ) ^ (-(2 : ℝ)) := by
      apply integral_mono_ae (proper_time_inverse_square_integrable hκ m)
        (shifted_rpow_Ioi_integrable (by norm_num : (1 : ℝ) < 2) hκ)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
      exact proper_time_inverse_square_pointwise hκ hα m
    _ = _ := by
      rw [shifted_rpow_Ioi_integral (by norm_num : (1 : ℝ) < 2) hκ]
      norm_num [Real.rpow_neg_one, one_div]

theorem source_coincidence_proper_time_bound {a τ : ℝ}
    (ha : 0 < a) (hτ : 0 < τ) (m : ℝ) :
    (∫ α : ℝ in Ioi 0, Real.exp (-α * m ^ 2) / (α + a ^ 2 * τ) ^ 2) ≤
      1 / (a ^ 2 * τ) :=
  proper_time_inverse_square_bound (mul_pos (sq_pos_of_pos ha) hτ) m

end UV
