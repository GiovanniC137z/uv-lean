import UV.ScalarRoutingJoint

/-! Gaussian integration with the full four-dimensional normalization,
then the Frullani parameter. -/
noncomputable section
namespace UV.ScalarRouting
open Real MeasureTheory Set
open scoped RealInnerProductSpace

theorem shift (a b x : ℝ) (p q : Q) :
    mix (‖q‖^2+a) (‖q+p‖^2+b) x =
    mix a b x + x*(1-x)*‖p‖^2 + ‖q+(1-x) • p‖^2 := by
  unfold mix
  rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,norm_smul,
      mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem gaussian (a b x : ℝ) (p : Q) {t : ℝ} (ht : 0<t) :
    (∫ q : Q, heat (‖q‖^2+a) (‖q+p‖^2+b) (x,t)) =
      t * exp (-mix a b x*t) * exp (-(x*(1-x)*‖p‖^2)*t) * (π/t)^2 := by
  have hg : (∫ q : Q,exp (-t*‖q‖^2)) = (π/t)^2 := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ht,finrank_euclideanSpace_fin]
    norm_num
  rw [←hg,←integral_add_right_eq_self (μ:=volume) (fun q : Q => exp (-t*‖q‖^2)) ((1-x) • p),
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [heat,shift, mul_assoc,←exp_add]
  congr 2
  ring

theorem pair_heat (a b x : ℝ) (p : Q) {t : ℝ} (ht : 0<t) :
    (∫ q : Q, pair a b p q (x,t)) =
      π^2 * frullaniIntegrand (mix a b x) (x*(1-x)*‖p‖^2) t := by
  have hi (v : Q) : Integrable (fun q : Q => heat (‖q‖^2+a) (‖q+v‖^2+b) (x,t)) := by
    by_contra h
    have he := gaussian a b x v ht
    rw [integral_undef h] at he
    exact (by positivity : 0<t*exp (-mix a b x*t)*exp (-(x*(1-x)*‖v‖^2)*t)*(π/t)^2).ne he
  have hq := hi 0
  have he := gaussian a b x 0 ht
  simp at he hq
  unfold pair frullaniIntegrand
  rw [integral_sub hq (hi p),he,gaussian a b x p ht]
  field_simp

theorem bubble {a b : ℝ} (ha : 0≤a) (hb : 0<b) (p : Q) :
    (∫ q,delta a b p q)/(2*π)^4 =
      1/(16*π^2)*(∫ x in Ioo (0:ℝ) 1,log (1+x*(1-x)*‖p‖^2/mix a b x)) := by
  obtain ⟨hi,he⟩ := joint ha hb p
  have hi' : Integrable (fun z => ∫ q,pair a b p q z) (μx.prod μt) := hi.integral_prod_right
  have hv : (∫ z,(∫ q,pair a b p q z) ∂μ) =
      π^2 * (∫ x in Ioo (0:ℝ) 1,log (1+x*(1-x)*‖p‖^2/mix a b x)) := by
    rw [μ,integral_prod _ hi',←integral_const_mul,μx]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have h := sub_pos.mpr hx.2
    have hx0 := hx.1
    have hu : 0<mix a b x := add_pos_of_nonneg_of_pos (mul_nonneg hx0.le ha) (mul_pos h hb)
    dsimp only
    rw [←frullani_integral hu (by positivity : 0≤x*(1-x)*‖p‖^2),←integral_const_mul,μt]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact pair_heat a b x p ht
  rw [he,hv]
  generalize (∫ x in Ioo (0:ℝ) 1,log (1+x*(1-x)*‖p‖^2/mix a b x)) = I
  field_simp
  ring

theorem gradient {b : ℝ} (hb : 0<b) (p : Q) :
    (∫ q,delta 0 b p q)/(2*π)^4 =
      1/(16*π^2)*(∫ x in Ioo (0:ℝ) 1,log (1+x*‖p‖^2/b)) := by
  rw [bubble le_rfl hb]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have h := sub_pos.mpr hx.2
  simp only [mix,mul_zero,zero_add]
  congr 2
  field_simp


/-- The measure here is ρ(s) ds. The scalar half-log determinant uses
the unshifted photon denominator and the signed bubble difference. -/
theorem half_log (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hs : ∀ᵐ s ∂ρ,0<s) (p : Q) :
    let L := fun s => s*(∫ x in Ioo (0:ℝ) 1,log (1+x*‖p‖^2/s))
    Integrable L ρ ∧ (∫ s,s/2*((∫ q,delta 0 s p q)/(2*π)^4) ∂ρ) =
      1/(32*π^2)*(∫ s,L s ∂ρ) := by
  intro L
  have hh : StronglyMeasurable L := by
    refine stronglyMeasurable_id.mul (StronglyMeasurable.integral_prod_right ?_)
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    fun_prop
  constructor
  · refine (integrable_const (‖p‖^2)).mono' hh.aestronglyMeasurable ?_
    filter_upwards [hs] with s h
    have hb (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
        ‖log (1+x*‖p‖^2/s)‖ ≤ ‖p‖^2/s := by
      have hp := hx.1
      rw [Real.norm_of_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))]
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_sub_cancel_left]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hx.2.le) h.le
    have hu := norm_setIntegral_le_of_norm_le_const (show volume (Ioo (0:ℝ) 1)<⊤ from measure_Ioo_lt_top) (fun x hx => hb x hx)
    rw [Real.volume_real_Ioo_of_le zero_le_one,sub_zero,mul_one] at hu
    unfold L
    rw [norm_mul,Real.norm_of_nonneg h.le]
    exact (mul_le_mul_of_nonneg_left hu h.le).trans_eq (mul_div_cancel₀ _ h.ne')
  · rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hs] with s h
    rw [gradient h]
    unfold L
    generalize (∫ x in Ioo (0:ℝ) 1,log (1+x*‖p‖^2/s)) = I
    ring

end UV.ScalarRouting
