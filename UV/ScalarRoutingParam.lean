import UV.Frullani
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-! Proper-time evaluation at fixed momentum. Absolute values commute
with both inner integrations since the ordering of the two routed
denominators is independent of the Feynman parameter and proper time. -/
noncomputable section
namespace UV.ScalarRouting
open Real MeasureTheory Set

def mix (a b x : ℝ) := x*a+(1-x)*b

theorem mix_pos {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < mix a b x := by
  rcases hx.1.eq_or_lt with h|h
  · simp [mix,←h,hb]
  exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr hx.2) hb.le)

theorem feynman {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ x in Ioo (0:ℝ) 1,1/(mix a b x)^2) = 1/(a*b) := by
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => x/(b*mix a b x)) (1/(mix a b x)^2) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hm := mix_pos ha hb hx
    have hv := (hasDerivAt_id' x).div ((((hasDerivAt_id' x).mul_const a).add
      (((hasDerivAt_id' x).const_sub 1).mul_const b)).const_mul b)
      (mul_pos hb hm).ne'
    convert hv using 1
    simp only [Pi.add_apply]
    unfold mix at *
    field_simp
    ring
  have hi : IntervalIntegrable (fun x => 1/(mix a b x)^2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (by unfold mix;fun_prop)
      (fun x hx => (sq_pos_of_pos (mix_pos ha hb hx)).ne')
  rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [mix,mul_comm]

def μx := volume.restrict (Ioo (0:ℝ) 1)
def μt := volume.restrict (Ioi (0:ℝ))
def μ := μx.prod μt
instance : SigmaFinite μx := by unfold μx; infer_instance
instance : SigmaFinite μt := by unfold μt; infer_instance
instance : SigmaFinite μ := by unfold μ; infer_instance

def heat (a b : ℝ) (z : ℝ × ℝ) := z.2 * exp (-(mix a b z.1 * z.2))

theorem base {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Integrable (heat a b) μ ∧ (∫ z,heat a b z ∂μ) = 1/(a*b) := by
  have hm : ∀ᵐ x ∂μx, x ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have ht : ∀ᵐ x ∂μx, Integrable (fun t => heat a b (x,t)) μt ∧
      (∫ t, heat a b (x,t) ∂μt)=1/(mix a b x)^2 := by
    filter_upwards [hm] with x hx
    have hp := mix_pos ha hb (Ioo_subset_Icc_self hx)
    have he : (∫ t,heat a b (x,t) ∂μt) = 1/(mix a b x)^2 := by
      have hu := integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hp
      norm_num [Real.rpow_two,Real.Gamma_one] at hu
      simpa only [μt,heat,one_div,inv_pow] using hu
    refine ⟨?_,he⟩
    by_contra h
    rw [integral_undef h] at he
    exact (by positivity : 0<1/(mix a b x)^2).ne he
  have hi : Integrable (heat a b) μ := by
    rw [μ,integrable_prod_iff (by apply Measurable.aestronglyMeasurable;unfold heat mix;fun_prop)]
    refine ⟨ht.mono fun _ h => h.1,?_⟩
    have h : Integrable (fun x => 1/(mix a b x)^2) μx := by
      by_contra h
      unfold μx at h
      have he := feynman ha hb
      rw [integral_undef h] at he
      exact (by positivity : 0<1/(a*b)).ne he
    apply h.congr
    filter_upwards [ht] with x hx
    rw [←hx.2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (exp_pos _).le)).symm
  refine ⟨hi,?_⟩
  rw [μ,integral_prod _ hi,integral_congr_ae (ht.mono fun _ h => h.2)]
  exact feynman ha hb

end UV.ScalarRouting
