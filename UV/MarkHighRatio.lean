import UV.MarkAverage

/-! The high-energy lower bound follows from the integrated linear minorant on the whole interval [0,15]. -/
noncomputable section
namespace UV.MarkThreshold
open MeasureTheory Real Set Filter UV.MeasuredFinish UV.DiracTransfer
open scoped Topology ENNReal
variable {t : ℝ}


theorem den_upper (ht : 1<t) : den t≤4*t^2/3 := by
  have hp : 0<t := by linarith
  have hu : √(1-1/t)*(1+1/(2*t))≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_sqrt (sub_nonneg.mpr (div_le_one_of_le₀ ht.le hp.le))]
    field_simp
    nlinarith
  rw [(denominator ht).2,mul_assoc (4*_)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hu) (by norm_num)

def minor (v : ℝ) := (1+v)*(1-v/248)

theorem minor_bound {v : ℝ} (ht : 16≤t) (hv : v∈Ioo (0:ℝ) 15) :
    minor v ≤ num t v := by
  have hp : 0<t := by linarith
  obtain ⟨ha,hb⟩ := hv
  have hw : 1+v ≤ w t v := by
    apply (le_div_iff₀ (sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hp).mpr (by linarith))))).mpr
    apply mul_le_of_le_one_right (by linarith)
    apply Real.sqrt_le_iff.mpr
    exact ⟨zero_le_one,by linarith [show 0≤(1+v)/t by positivity]⟩
  have hm : 1-v/248 ≤ ballMark (√v)^2 := by
    have h := mark_lower (√v)
    rw [sq_sqrt ha.le] at h
    nlinarith [sq_nonneg (ballMark (√v)-1)]
  exact mul_le_mul hw hm (by linarith) (w_nonneg _ _ ha.le)

theorem minor_integral :
    IntegrableOn minor (Ioc 0 15) ∧ (∫ v in Ioc 0 (15:ℝ),minor v) = 60765/496 := by
  let P := fun v : ℝ => v+247*v^2/496-v^3/744
  have hd (v : ℝ) : HasDerivAt P (minor v) v := by
    unfold P minor
    convert ((hasDerivAt_id' v).add ((((hasDerivAt_id' v).pow 2).const_mul 247).div_const 496)).sub
      (((hasDerivAt_id' v).pow 3).div_const 744) using 1
    ring
  have hc : Continuous minor := by unfold minor; fun_prop
  have hi := hc.intervalIntegrable 0 15 (μ:=volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hi
  rw [intervalIntegral.integral_of_le (by norm_num)] at he
  exact ⟨hi.1,he.trans (by norm_num [P])⟩

theorem ratio_high (ht : 16≤t) :
    let k := 3*(1-15/500)^2/(4*t^2)*(15+15^2/2)
    k ≤ R t ∧ 89/t^2 < k := by
  intro k
  have ht' : 1<t := by linarith
  have hp : 0<t := by linarith
  have hu : Ioc (0:ℝ) 15 ⊆ Ioc 0 (t-1) := Ioc_subset_Ioc_right (by linarith)
  have hi := num_int ht'
  have hb : 60765/496 ≤ ∫ v in Ioc 0 (t-1),num t v := by
    rw [←minor_integral.2]
    refine le_trans (integral_mono_ae minor_integral.1 (hi.mono_set hu) ?_)
      (setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ h => hu h))
    · rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using minor_bound ht hv
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv using num_nonneg hv.1.le
  refine ⟨(le_div_iff₀ (den_pos ht')).mpr ((mul_le_mul_of_nonneg_left (den_upper ht') ?_).trans
    (le_trans ?_ hb)),?_⟩
  all_goals unfold k;field_simp;norm_num

theorem ratio_floor (ht : 1<t) : 1/t^2 ≤ R t := by
  rcases le_total t 16 with h|h
  · exact ratio_low ht h
  exact le_trans (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤89) (sq_nonneg t))
    ((ratio_high h).2.le.trans (ratio_high h).1)
end UV.MarkThreshold
