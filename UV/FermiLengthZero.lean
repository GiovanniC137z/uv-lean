import UV.FermiLengthLog
import UV.FermiLengthRemainder

/-! Radial integration of the zero winding, including absolute Fubini
at zero mass. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology

namespace UV.Length

private theorem kernel {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    (∫ x in Ioi a, (x^3-a^2*x)*exp (-s*x^2)) = exp (-s*a^2)/(2*s^2) := by
  let F := fun x : ℝ => -(s*(x^2-a^2)+1)/(2*s^2)*exp (-s*x^2)
  have hd (x : ℝ) : HasDerivAt F ((x^3-a^2*x)*exp (-s*x^2)) x := by
    have d := (hasDerivAt_id' x).pow 2
    convert (((((d.sub_const (a^2)).const_mul s).add_const 1).neg.div_const
        (2*s^2)).mul (d.const_mul (-s)).exp) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one,Pi.pow_apply,Pi.neg_apply]
    field_simp
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have h (p : ℕ) : Tendsto (fun x : ℝ => (x^2)^p*exp (-s*x^2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,rpow_natCast,neg_mul] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p:ℝ) s hs).comp
          (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
    have lim := ((((h 1).sub ((h 0).const_mul (a^2))).const_mul s).add (h 0)).neg.div_const (2*s^2)
    simp only [mul_zero,sub_zero,add_zero,neg_zero,zero_div] at lim
    refine lim.congr' (Eventually.of_forall fun x => ?_)
    unfold F; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x) (fun x hx =>
    mul_nonneg (by
      have e : a < x := hx
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha e.le 2) (ha.trans e.le)])
        (exp_pos _).le) ht]
  unfold F
  ring

def zeroWinding (l m : ℝ) (t : ℝ) := density l t * exp (-m^2*t)/t^2

set_option maxHeartbeats 600000 in
theorem zero_winding {l m : ℝ} (hl : 0 < l) (hm : 0 ≤ m) :
    radial (l*m) = (l^4/2)*(∫ t in Ioi (0:ℝ), zeroWinding l m t) := by
  let a := l*m
  have ha : 0 ≤ a := mul_nonneg hl.le hm
  let F := fun (x t : ℝ) => (x^3-a^2*x)*(density l t * exp (-(x/l)^2*t))
  have htr (x : ℝ) (hx : x ∈ Ioi a) :
      (∫ t in Ioi (0:ℝ), F x t) = (x^3-a^2*x)*logTerm x := by
    have hp : 0 ≤ x := ha.trans (le_of_lt hx)
    unfold F
    rw [integral_const_mul,heat_log hl (div_nonneg hp hl.le),mul_div_cancel₀ _ hl.ne']
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi a)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply (integrable_prod_iff (f:=Function.uncurry F) ?_).mpr
    · constructor
      · refine .of_forall (fun x => ?_)
        exact (heat_log_integrable hl (x/l)).const_mul (x^3-a^2*x)
      have hi : IntegrableOn (fun x => (x^3-a^2*x)*logTerm x) (Ioi 0) := by
        change Integrable _ _
        refine ((log_integrable 3).sub ((log_integrable 1).const_mul (a^2))).congr ?_
        filter_upwards with x
        simp only [Pi.sub_apply]; ring
      refine (hi.mono_set (Ioi_subset_Ioi ha)).congr ?_
      filter_upwards [ae_restrict_mem (s:=Ioi a) measurableSet_Ioi] with x hx
      change (x^3-a^2*x)*logTerm x = ∫ t in Ioi (0:ℝ), ‖F x t‖
      rw [←htr x hx]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have e : a < x := hx
      have hn : 0 ≤ x^3-a^2*x := by
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha e.le 2) (ha.trans e.le)]
      exact (norm_of_nonneg (mul_nonneg hn
        (mul_nonneg (density_bound hl ht).1 (exp_pos _).le))).symm
    · exact (show Measurable (fun z : ℝ × ℝ => z.1^3-a^2*z.1) by fun_prop).aestronglyMeasurable.mul
        (((measurable_density hl).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (show Measurable (fun z : ℝ × ℝ => exp (-(z.1/l)^2*z.2)) by fun_prop).aestronglyMeasurable)
  calc
    _ = ∫ x in Ioi a, ∫ t in Ioi (0:ℝ), F x t :=
      setIntegral_congr_fun measurableSet_Ioi (fun x hx => (htr x hx).symm)
    _ = ∫ t in Ioi (0:ℝ), ∫ x in Ioi a, F x t := integral_integral_swap hF
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change 0 < t at ht
      have h (x : ℝ) : F x t = density l t * ((x^3-a^2*x)*exp (-(t/l^2)*x^2)) := by
        dsimp only [F]
        rw [show -(x/l)^2*t = -(t/l^2)*x^2 by ring]
        ring
      simp_rw [h]
      rw [integral_const_mul,kernel (by positivity) ha]
      unfold zeroWinding a
      rw [show -(t/l^2)*(l*m)^2 = -m^2*t by field_simp]
      field_simp

end UV.Length
