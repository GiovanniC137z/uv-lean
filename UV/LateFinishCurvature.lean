import UV.BesselMoments

/-! Separated four-dimensional curvature trace. The positive spectral
measure is arbitrary and its first moment need not be finite. -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory Real Filter Set
open scoped ENNReal Topology

def separatedKernel (r s : ℝ) := √s/(4*π^2*r)*modifiedBesselK 1 (r*√s)

theorem separated_heat {r s : ℝ} (hr : 0<r) (hs : 0<s) :
    (∫ t in Ioi 0, ((4*π*t)^2)⁻¹*exp (-(r^2/(4*t))-s*t)) = separatedKernel r s := by
  let f := fun t => t^(-(2:ℝ))*exp (-t-(r*√s)^2/(4*t))
  have eqn : (∫ t in Ioi 0,f t) = s * (∫ t in Ioi 0,f (s*t)) := by
    rw [integral_comp_mul_left_Ioi f 0 hs,mul_zero,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  unfold separatedKernel
  rw [modifiedBesselK_schlafli _ (mul_pos hr (sqrt_pos_of_pos hs)),Real.rpow_one,
    show -(1:ℝ)-1= -2 by norm_num,eqn]
  simp only [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0<t := ht
  dsimp only [f]
  rw [Real.rpow_neg (mul_pos hs hp).le,Real.rpow_two,
    show -(s*t)-(r*√s)^2/(4*(s*t)) = -(r^2/(4*t))-s*t by
      rw [mul_pow,Real.sq_sqrt hs.le]; field_simp; ring]
  field_simp
  nlinarith [Real.sq_sqrt hs.le]

private def shape (z : ℝ) := ∫ t in Ioi (0:ℝ),exp (-t-z^2/(4*t))

private theorem shape_eq {z : ℝ} (hz : 0<z) : z*modifiedBesselK 1 z = shape z := by
  rw [←modifiedBesselK_order_reflection,modifiedBesselK_schlafli _ hz,Real.rpow_neg_one]
  simp only [neg_neg,sub_self,Real.rpow_zero,one_mul,shape]
  generalize (∫ t in Ioi (0:ℝ),exp (-t-z^2/(4*t))) = a
  field_simp

private theorem shape_le (z : ℝ) : shape z ≤ 1 := by
  have b : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖exp (-t-z^2/(4*t))‖≤exp (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0<t := ht
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_exp.mpr (sub_le_self _ (by positivity))
  refine le_trans (integral_mono_ae (f:=fun t => exp (-t-z^2/(4*t)))
    ((integrableOn_exp_neg_Ioi 0).mono' (Measurable.aestronglyMeasurable (by fun_prop)) b)
    (integrableOn_exp_neg_Ioi 0) (b.mono fun t h => (le_abs_self _).trans h)) ?_
  rw [integral_exp_neg_Ioi,neg_zero,exp_zero]

private theorem shape_limit : Tendsto shape (𝓝 0) (𝓝 1) := by
  have e : (∫ t in Ioi (0:ℝ), exp (-t)) = 1 := by rw [integral_exp_neg_Ioi,neg_zero,exp_zero]
  rw [←e]
  unfold shape
  refine tendsto_integral_filter_of_dominated_convergence (fun t => exp (-t))
    (.of_forall fun z => Measurable.aestronglyMeasurable (by fun_prop)) ?_
    (integrableOn_exp_neg_Ioi 0) ?_
  · filter_upwards with z
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0<t := ht
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_exp.mpr (sub_le_self _ (by positivity))
  · refine ae_of_all _ fun t => ?_
    simpa using (show Continuous (fun z : ℝ => exp (-t-z^2/(4*t))) by fun_prop).tendsto 0

def separatedTrace (ν : Measure ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi 0, ENNReal.ofReal (3/2*s*separatedKernel r s) ∂ν

/-- r² times the negative curvature trace in the separated spectral
representation, including infinite first moment by Fatou's lemma. -/
theorem curvature_floor (ν : Measure ℝ) :
    Tendsto (fun r => ENNReal.ofReal (r^2)*separatedTrace ν r) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (3/(8*π^2)) * ∫⁻ s in Ioi 0, ENNReal.ofReal s ∂ν)) := by
  let c := 3/(8*π^2)
  have cp : 0<c := by unfold c; positivity
  let F := fun r s => ENNReal.ofReal (c*s*shape (r*√s))
  have me (r) : Measurable (F r) := by
    have m : Measurable (fun p : ℝ×ℝ => exp (-p.2-(r*√p.1)^2/(4*p.2))) := by fun_prop
    exact (Measurable.mul (measurable_const.mul measurable_id)
      (m.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi 0))).measurable).ennreal_ofReal
  have target : (∫⁻ s in Ioi 0, ENNReal.ofReal (c*s) ∂ν) =
      ENNReal.ofReal c * ∫⁻ s in Ioi 0, ENNReal.ofReal s ∂ν := by
    simp_rw [ENNReal.ofReal_mul cp.le]
    rw [lintegral_const_mul _ (by fun_prop)]
  rw [←target]
  have lim : Tendsto (fun r => ∫⁻ s in Ioi 0,F r s ∂ν) (𝓝[>] 0)
      (𝓝 (∫⁻ s in Ioi 0, ENNReal.ofReal (c*s) ∂ν)) := by
    rw [tendsto_iff_seq_tendsto]
    intro u hu
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · apply le_trans _ (lintegral_liminf_le (μ:=ν.restrict (Ioi 0))
        (f:=fun n => F (u n)) (fun _ => me _))
      apply lintegral_mono
      intro s
      have h : Tendsto (fun n => u n * √s) atTop (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_iff.mp hu).1.mul_const (√s)
      have a : Tendsto (fun n => F (u n) s) atTop (𝓝 (ENNReal.ofReal (c*s))) := by
        simpa [F,Function.comp_def] using ENNReal.tendsto_ofReal ((shape_limit.comp h).const_mul (c*s))
      exact a.liminf_eq.ge
    · refine limsup_le_of_le (h:=?_)
      filter_upwards with n
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (mul_nonneg cp.le (le_of_lt hs)) (shape_le _))
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0<r := hr
  unfold separatedTrace
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h : 0<s := hs
  dsimp only [F,c,separatedKernel]
  rw [←ENNReal.ofReal_mul (sq_nonneg r),←shape_eq (by positivity)]
  congr 1
  field_simp
  ring

end UV.LateFinish
