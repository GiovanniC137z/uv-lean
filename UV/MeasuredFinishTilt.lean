import UV.CarrierWitnessTilt
import UV.MeasuredFinishPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A4 shell interaction on the real Gaussian cylinder. The constants
in the translation estimate are independent of the spacetime volume. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory ProbabilityTheory Real Set
open DiracTransfer RestShell CarrierTilt

theorem shell_lipschitz (a b : ℝ) : |ballMark a-ballMark b|≤|a-b| := by
  have hi (t : ℝ) : Integrable (fun w : BallSpace => cos (t * w 0)) shell := by
    apply (integrable_const 1).mono' ((by fun_prop : Continuous _).aestronglyMeasurable)
    filter_upwards with w
    exact (Real.norm_eq_abs _).trans_le (abs_cos_le_one _)
  rw [ballMark,ballMark,normal_shell_axis_cosine,normal_shell_axis_cosine,
    ←integral_sub (hi a) (hi b),←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hw : ∀ᵐ w ∂shell, ‖w‖<1 := by
    simpa [Metric.mem_ball] using (ae_cond_mem (μ:=(volume : Measure BallSpace))
      (s:=Metric.ball (0:BallSpace) 1) measurableSet_ball)
  apply le_trans (integral_mono_ae ((hi a).sub (hi b)).norm (integrable_const |a-b|) ?_)
  · simp
  filter_upwards [hw] with w h
  have hh : |w 0| ≤ 1 := by rw [←Real.norm_eq_abs]; exact (PiLp.norm_apply_le w 0).trans h.le
  simp only [Pi.sub_apply,Real.norm_eq_abs,Real.cos_sub_cos,abs_mul]
  have h1 := abs_sin_le_one ((a*w 0+b*w 0)/2)
  have h2 := Real.abs_sin_le_abs (x:=(a*w 0-b*w 0)/2)
  rw [←sub_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h2
  have h3 := mul_le_of_le_one_left (abs_nonneg (sin ((a*w 0-b*w 0)/2))) h1
  norm_num only [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [sub_mul] at h2
  nlinarith [mul_le_of_le_one_right (abs_nonneg (a-b)) hh]

private theorem mark_interval (a : ℝ) : 1-ballMark a ∈ Icc (0:ℝ) 2 := by
  have h : |ballMark a|≤1 := (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _)
  rw [abs_le] at h
  exact ⟨by linarith,by linarith⟩

def osDensity (e m L b y : ℝ) :=
  e^2*m^4*((1-ballMark (e*L^2*b))*(1-ballMark (e*L*y)))

theorem density_range (e m L b y : ℝ) : osDensity e m L b y ∈ Icc (0:ℝ) (4*e^2*m^4) := by
  have h := mark_interval (e*L^2*b)
  have k := mark_interval (e*L*y)
  unfold osDensity
  refine ⟨mul_nonneg (by positivity) (mul_nonneg h.1 k.1),?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h.2 k.2 k.1 (by norm_num))
    (by positivity : 0≤e^2*m^4)).trans_eq (by ring)

def osConstant (e m L : ℝ) := e^2*m^4*2*(|e*L^2|+|e*L|)

theorem density_difference (e m L b y b' y' : ℝ) :
    |osDensity e m L b' y' - osDensity e m L b y| ≤
      osConstant e m L*(|b'-b|+|y'-y|) := by
  let A t := 1-ballMark (e*L^2*t)
  let B t := 1-ballMark (e*L*t)
  have hA : |A b'-A b| ≤ |e*L^2| * |b'-b| := by
    unfold A
    rw [sub_sub_sub_cancel_left,abs_sub_comm,←abs_mul,mul_sub]
    exact shell_lipschitz _ _
  have hB : |B y'-B y| ≤ |e*L| * |y'-y| := by
    unfold B
    rw [sub_sub_sub_cancel_left,abs_sub_comm,←abs_mul,mul_sub]
    exact shell_lipschitz _ _
  have a : |A b| ≤ 2 := by rw [abs_of_nonneg (mark_interval _).1]; exact (mark_interval _).2
  have c : |B y'| ≤ 2 := by rw [abs_of_nonneg (mark_interval _).1]; exact (mark_interval _).2
  change |e^2*m^4*(A b'*B y')-e^2*m^4*(A b*B y)| ≤ _
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤e^2*m^4),
    show A b'*B y'-A b*B y=(A b'-A b)*B y'+A b*(B y'-B y) by ring,
    osConstant,mul_assoc (e^2*m^4) 2,mul_assoc (e^2*m^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply le_trans (add_le_add (mul_le_mul hA c (abs_nonneg _) (by positivity))
    (mul_le_mul a hB (abs_nonneg _) (by norm_num)))
  nlinarith [mul_nonneg (abs_nonneg (e*L^2)) (abs_nonneg (y'-y)),
    mul_nonneg (abs_nonneg (e*L)) (abs_nonneg (b'-b))]

variable {μ : Measure Ω}

theorem gaussian_tilt (hμ : Free μ) {S : Ω→ℝ} (mS : Measurable S) (hS : ∀ z, 0≤S z)
    (f : V) (h D : ℝ) (hd : ∀ᵐ z ∂μ, |S (translate (h • f) z) - S z| ≤ D) :
    |log ((∫ z, exp (h*z f) * exp (-S z) ∂μ) / (∫ z, exp (-S z) ∂μ)) -
      h^2*‖f‖^2/2| ≤ D := by
  haveI := free_probability hμ
  let B := fun z => exp (-S z)
  let T := translate (h • f)
  let Z := ∫ z, B z ∂μ
  let Y := ∫ z, B (T z) ∂μ
  have mB : Measurable B := by unfold B; fun_prop
  have hb (z) : ‖B z‖≤1 := by
    unfold B; rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]; exact neg_nonpos.mpr (hS _)
  have ib : Integrable B μ := (integrable_const 1).mono' mB.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  have it : Integrable (fun z => B (T z)) μ := (integrable_const 1).mono'
    (mB.comp (translate_measurable _)).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => hb _)
  have hz : 0<Z := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) ib).mpr
    simp [Function.support]
  have lo : exp (-D)*Z ≤ Y := by
    unfold Z Y; rw [←integral_const_mul]
    apply integral_mono_ae (ib.const_mul _) it
    filter_upwards [hd] with z hz'
    unfold B T; rw [←exp_add,exp_le_exp]; linarith [(abs_le.mp hz').2]
  have up : Y ≤ exp D*Z := by
    unfold Z Y; rw [←integral_const_mul]
    apply integral_mono_ae it (ib.const_mul _)
    filter_upwards [hd] with z hz'
    unfold B T; rw [←exp_add,exp_le_exp]; linarith [(abs_le.mp hz').1]
  have num : (∫ z, exp (h*z f) * exp (-S z) ∂μ) = exp (h^2*‖f‖^2/2) * Y := by
    unfold Y T
    rw [←cameron hμ _ B mB,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [linear_two hμ h 0 f f] with z hz'
    simp only [zero_smul,add_zero,zero_mul] at hz'
    unfold wx B
    rw [←mul_assoc,←exp_add (h^2*‖f‖^2/2),hz',norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    congr 2
    ring
  have hy := lt_of_lt_of_le (mul_pos (exp_pos _) hz) lo
  change |log (_ / Z) - _| ≤ D
  rw [num,mul_div_assoc,log_mul (exp_pos _).ne' (div_pos hy hz).ne',log_exp,add_sub_cancel_left]
  rw [abs_le,le_log_iff_exp_le (div_pos hy hz),log_le_iff_le_exp (div_pos hy hz)]
  exact ⟨(le_div_iff₀ hz).mpr lo,(div_le_iff₀ hz).mpr up⟩


variable {Q E F : Type*} [MeasurableSpace Q] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- The arguments are the two measured fields and their shifts
under the free Cameron translation. Their Hilbert norms retain all
components. The size of the variation is measured in spacetime L¹. -/
theorem marked_tilt (hμ : Free μ) (ρ : Measure Q) [IsFiniteMeasure ρ]
    (e m L : ℝ) (f : V) (h : ℝ)
    (B : Ω→Q→E) (Y : Ω→Q→F)
    (mB : Measurable (fun v : Ω×Q => ‖B v.1 v.2‖))
    (mY : Measurable (fun v : Ω×Q => ‖Y v.1 v.2‖))
    (b : Q→E) (y : Q→F)
    (hshift : ∀ᵐ z ∂μ, ∀ᵐ q ∂ρ,
      B (translate (h • f) z) q = B z q + h • b q ∧
      Y (translate (h • f) z) q = Y z q + h • y q)
    (hi : Integrable (fun q => ‖b q‖+‖y q‖) ρ) :
    let S := fun z => ∫ q, osDensity e m L ‖B z q‖ ‖Y z q‖ ∂ρ
    |log ((∫ z, exp (h*z f) * exp (-S z) ∂μ) / (∫ z, exp (-S z) ∂μ)) -
      h^2*‖f‖^2/2| ≤ osConstant e m L * |h| * ∫ q, ‖b q‖+‖y q‖ ∂ρ := by
  intro S
  let D := fun z q => osDensity e m L ‖B z q‖ ‖Y z q‖
  have hc : Continuous ballMark := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [Real.dist_eq] using shell_lipschitz a b
  have hD : Measurable (Function.uncurry D) := by
    have h := hc.measurable
    unfold Function.uncurry D osDensity
    exact measurable_const.mul ((measurable_const.sub (h.comp (measurable_const.mul mB))).mul
      (measurable_const.sub (h.comp (measurable_const.mul mY))))
  have hd (z) : Integrable (D z) ρ := by
    apply (integrable_const (4*e^2*m^4)).mono'
      (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    filter_upwards with q
    have a := density_range e m L ‖B z q‖ ‖Y z q‖
    exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg a.1).trans_le a.2)
  apply gaussian_tilt hμ hD.stronglyMeasurable.integral_prod_right.measurable
    (fun z => integral_nonneg (fun _ => (density_range _ _ _ _ _).1))
  filter_upwards [hshift] with z hz
  let T := translate (h • f)
  have ht : S (T z)-S z = ∫ q, D (T z) q-D z q ∂ρ := (integral_sub (hd _) (hd _)).symm
  rw [ht,←Real.norm_eq_abs,←integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards [hz] with q hq
  rw [Real.norm_eq_abs]
  apply (density_difference e m L _ _ _ _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold osConstant; positivity)
  rw [mul_add]
  apply add_le_add
  · apply (abs_norm_sub_norm_le _ _).trans
    unfold T; rw [hq.1,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  · apply (abs_norm_sub_norm_le _ _).trans
    unfold T; rw [hq.2,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]

end UV.MeasuredFinish
