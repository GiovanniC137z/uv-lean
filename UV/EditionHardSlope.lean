import UV.EditionParseEnergy
import UV.ComplexExponentialIntegral

/-! A radial derivative of the 248-ball mark is controlled by the cosine
integral with its section exponent raised by one. The heat loss here is
the real restriction of the shell's entire exponential integral. -/
noncomputable section
namespace UV.EditionHard
open UV.EditionParse MeasureTheory Real Set
open scoped Topology

theorem raised (t : ℝ) :
    v t = -(t * (ratio 246 * normalBallCosine (α 246 + 1) t)) / 249 := by
  have ha : 0 ≤ α 246 := by norm_num [α]
  have eq : normalBallCosine (α 246 + 1) t =
      normalBallCosineCurvature (α 246) t + normalBallCosine (α 246) t := by
    have hw := normal_section_weight_continuous ha
    unfold normalBallCosine normalBallCosineCurvature
    rw [←intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
      (Continuous.intervalIntegrable (by fun_prop) ..)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
    have h : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
    simp only [normalBallSectionWeight,Real.rpow_add_one' h (show α 246+1 ≠ 0 by positivity)]
    ring
  have hd := (axis_ode t).2.2
  rw [show χ 246 t = ratio 246 * normalBallCosine (α 246) t from
    normal_ball_axis_characteristic 246 t,a] at hd
  rw [eq]
  linarith

theorem radial_slope :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0 ≤ t → |v t| ≤ C * t / (1+t)^3 := by
  obtain ⟨B,hB,h⟩ := normal_ball_cosine_decay (show 0 ≤ α 246 + 1 by norm_num [α])
  have hc : Continuous (fun t => |normalBallCosine (α 246 + 1) t|) :=
    (continuous_iff_continuousAt.mpr fun x =>
      (normal_ball_cosine_derivatives (by norm_num [α]) x).1.continuousAt).abs
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
  let K := B + |M|
  have hk : 0<K := by unfold K; positivity
  refine ⟨8*K*(1+|ratio 246|),by positivity,fun t ht => ?_⟩
  have hb : |normalBallCosine (α 246+1) t| * (1+t)^3 ≤ 8*K := by
    rcases le_total t 1 with h1|h1
    · have hmt := hM t ⟨ht,h1⟩
      rw [Real.norm_eq_abs,abs_abs] at hmt
      apply (mul_le_mul (hmt.trans (show M ≤ K by unfold K; linarith [le_abs_self M]))
        (pow_le_pow_left₀ (by positivity) (show 1+t≤2 by linarith) 3) (by positivity) hk.le).trans
      linarith
    have hh := (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mp (h t h1)
    have ht' : (1+t)^3 ≤ 8*t^(α 246+1+1) := by
      calc
        _ ≤ (2*t)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow,show (2:ℝ)^3=8 by norm_num]
          exact mul_le_mul_of_nonneg_left (by rw [←Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le h1; norm_num [α]) (by norm_num)
    apply (mul_le_mul_of_nonneg_left ht' (abs_nonneg _)).trans
    unfold K
    linarith [abs_nonneg M]
  rw [raised,abs_div,abs_neg,abs_mul,abs_of_nonneg ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<249)]
  apply (le_div_iff₀ (by positivity)).mpr
  have hb' := mul_le_mul_of_nonneg_left hb (show 0≤t*|ratio 246| by positivity)
  nlinarith only [hb',mul_nonneg ht hk.le,mul_nonneg (mul_nonneg ht hk.le) (abs_nonneg (ratio 246))]

def loss (z : ℝ) := (∫ t in (0:ℝ)..z^2, exponentialIntegralRemainder t)/2

theorem loss_heat {z : ℝ} (hz : 0<z) :
    (loss z:ℂ) = complexEin ((z^2:ℝ):ℂ)/2 := by
  rw [complexEin_real_scaled (by positivity),loss]
  push_cast
  rfl

theorem loss_lower {z : ℝ} (hz : 0<z) : log z + 1/4 ≤ loss z := by
  have h := setIntegral_nonneg (s:=Ioi (z^2)) (μ:=volume)
    (f:=fun t : ℝ => exp (-t)/t) measurableSet_Ioi (fun t ht => div_nonneg (exp_nonneg _) ((sq_nonneg z).trans (le_of_lt ht)))
  rw [loss,←exponentialIntegral_exact_remainder (by positivity),Real.log_pow]
  change 0 ≤ exponentialIntegral (z^2) at h
  push_cast
  linarith [one_half_lt_eulerMascheroniConstant]

theorem loss_derivative {z : ℝ} (hz : 0<z) :
    HasDerivAt loss ((1-exp (-(z^2)))/z) z := by
  have hi := exponentialIntegral_remainder_intervalIntegrable (sq_nonneg z)
  have hc : ContinuousAt exponentialIntegralRemainder (z^2) := by
    unfold exponentialIntegralRemainder
    exact (continuousAt_const.sub (continuousAt_id.neg.rexp)).div continuousAt_id (by positivity)
  have d := intervalIntegral.integral_hasDerivAt_right hi
    (show Measurable exponentialIntegralRemainder by unfold exponentialIntegralRemainder; fun_prop).aestronglyMeasurable.stronglyMeasurableAtFilter hc
  have hw : HasDerivAt (fun x : ℝ => x^2) (2*z) z := by simpa using (hasDerivAt_id' z).pow 2
  convert (d.comp (h := fun x : ℝ => x^2) z hw).div_const 2 using 1
  unfold exponentialIntegralRemainder
  field_simp

end UV.EditionHard
