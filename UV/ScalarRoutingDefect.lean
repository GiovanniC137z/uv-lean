import UV.ScalarRoutingWick
import UV.ScalarRoutingGauss

/-! The difference of the two transverse traces supplies an
integrable, nonnegative correction to the scalar half-log. -/
noncomputable section
namespace UV.ScalarRouting
open Matrix MeasureTheory Real
open scoped RealInnerProductSpace

def defect (p q : Q) := 1-⟪unit q,unit (q+p)⟫^2

def extra (s : ℝ) (p q : Q) := defect p q/(‖q‖^2*(‖q+p‖^2+s))

theorem defect_bound (p q : Q) (hq : q≠0) (hk : q+p≠0) :
    0 ≤ defect p q ∧ defect p q * (‖q‖+1)^2 ≤ 2*(1+‖p‖^2) := by
  have hu := abs_real_inner_le_norm (unit q) (unit (q+p))
  rw [normalized hq,normalized hk] at hu
  have hn : 0 ≤ defect p q := by
    unfold defect
    nlinarith [sq_abs ⟪unit q,unit (q+p)⟫,abs_nonneg ⟪unit q,unit (q+p)⟫]
  have hj : defect p q ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hv : defect p q * ‖q‖^2 ≤ ‖p‖^2 := by
    have he : ‖q‖ * ⟪unit q,unit (q+p)⟫ = ⟪q,unit (q+p)⟫ := by
      rw [←real_inner_smul_left]
      simp [unit,smul_smul,norm_ne_zero_iff.mpr hq]
    have ht : ‖p‖^2 = ‖(q+p)-q‖^2 := by rw [add_sub_cancel_left]
    rw [norm_sub_sq_real,← show ‖q+p‖ * ⟪q,unit (q+p)⟫=⟪q+p,q⟫ by
      rw [real_inner_comm q (q+p),←real_inner_smul_right]
      simp [unit,smul_smul,norm_ne_zero_iff.mpr hk]] at ht
    unfold defect
    nlinarith [sq_nonneg (‖q+p‖ - ⟪q,unit (q+p)⟫),congrArg (fun x : ℝ => x^2) he]
  refine ⟨hn,?_⟩
  nlinarith [mul_nonneg hn (sq_nonneg (‖q‖-1))]

theorem ae_good (p : Q) : ∀ᵐ q : Q, q≠0 ∧ q+p≠0 := by
  have h (v : Q) : ∀ᵐ q : Q,q≠v := by simp [ae_iff]
  filter_upwards [h 0,h (-p)] with q hq hk
  exact ⟨hq,fun he => hk (eq_neg_of_add_eq_zero_left he)⟩

theorem extra_bound {s : ℝ} (hs : 0<s) (p q : Q) (hq : q≠0) (hk : q+p≠0) :
    0 ≤ extra s p q ∧ extra s p q ≤
      (2*(1+‖p‖^2)*(2+2*(‖p‖+1)^2/s)) * (1/(‖q‖^2*(‖q‖+1)^3)) := by
  obtain ⟨hn,hb⟩ := defect_bound p q hq hk
  have hr := norm_pos_iff.mpr hq
  have hv := (div_le_iff₀ (by positivity : 0<‖q+p‖^2+s)).mpr (gap p q hs)
  unfold extra
  refine ⟨by positivity,?_⟩
  calc
    _ = (defect p q*(‖q‖+1)^2)*((‖q‖+1)^2/(‖q+p‖^2+s))*
      (1/(‖q‖^2*(‖q‖+1)^4)) := by field_simp
    _ ≤ _ := by gcongr <;> norm_num

theorem extra_int {s : ℝ} (hs : 0<s) (p : Q) :
    Integrable (extra s p) ∧ 0 ≤ ∫ q,extra s p q := by
  refine ⟨?_,integral_nonneg_of_ae ((ae_good p).mono
    fun q h => (extra_bound hs p q h.1 h.2).1)⟩
  refine (radial.const_mul (2*(1+‖p‖^2)*(2+2*(‖p‖+1)^2/s))).mono'
    (by apply Measurable.aestronglyMeasurable;unfold extra defect unit;fun_prop) ?_
  filter_upwards [ae_good p] with q h
  obtain ⟨hn,hb⟩ := extra_bound hs p q h.1 h.2
  rwa [Real.norm_of_nonneg hn]

theorem transverse_response {s : ℝ} (hs : 0<s) (p : Q) :
    (∫ q, 3/((‖q‖^2)*(‖q‖^2+s)) - (C 0 q*C s (q+p)).trace) =
    3*(∫ q,delta 0 s p q) + (∫ q,extra s p q) := by
  rw [←integral_const_mul,←integral_add ((tail le_rfl hs p).const_mul _) (extra_int hs p).1]
  apply integral_congr_ae
  filter_upwards [ae_good p] with q h
  simp only [C,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,add_zero,
    transverse_trace h.1 h.2,delta,extra,defect]
  have := norm_pos_iff.mpr h.1
  field_simp
  ring


theorem spectral_extra (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hs : ∀ᵐ s ∂ρ,0<s)
    (hm : Integrable (fun s => s) ρ) (p : Q) :
    Integrable (fun s => s*(∫ q, extra s p q)) ρ ∧
    0 ≤ 1/2 * (∫ s,s*((∫ q, extra s p q)/(2*π)^4) ∂ρ) := by
  have hx : StronglyMeasurable (fun s => ∫ q, extra s p q) := by
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry extra defect unit
    fun_prop
  constructor
  · let R := ∫ q : Q, 1/(‖q‖^2*(‖q‖+1)^3)
    have hi := (((hm.const_mul 2).add (integrable_const (2*(‖p‖+1)^2))).const_mul
      (2*(1+‖p‖^2))).mul_const R
    refine hi.mono' (stronglyMeasurable_id.mul hx).aestronglyMeasurable ?_
    filter_upwards [hs] with s h
    obtain ⟨hj,hk⟩ := extra_int h p
    have ht := integral_mono_ae hj (radial.const_mul (2*(1+‖p‖^2)*(2+2*(‖p‖+1)^2/s)))
      ((ae_good p).mono fun q hq => (extra_bound h p q hq.1 hq.2).2)
    rw [integral_const_mul] at ht
    rw [Real.norm_of_nonneg (mul_nonneg h.le hk)]
    apply (mul_le_mul_of_nonneg_left ht h.le).trans_eq
    unfold R
    simp only [Pi.add_apply]
    field_simp
  · apply mul_nonneg (by norm_num)
    apply integral_nonneg_of_ae
    filter_upwards [hs] with s h
    exact mul_nonneg h.le (div_nonneg (extra_int h p).2 (by positivity))

theorem full_response (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hs : ∀ᵐ s ∂ρ,0<s)
    (hm : Integrable (fun s => s) ρ) (p : Q) :
    (∫ s, s/2*((∫ q,3/(‖q‖^2*(‖q‖^2+s))-(C 0 q*C s (q+p)).trace)/(2*π)^4) ∂ρ) =
    3*(1/(32*π^2)*(∫ s,s*(∫ x in Set.Ioo (0:ℝ) 1,log (1+x*‖p‖^2/s)) ∂ρ)) +
      1/2*(∫ s,s*((∫ q,extra s p q)/(2*π)^4) ∂ρ) := by
  have hi := (half_log ρ hs p).1.const_mul (1/(32*π^2))
  have hj : Integrable (fun s => s*((∫ q,extra s p q)/(2*π)^4)) ρ := by
    simp_rw [←mul_div_assoc]
    exact (spectral_extra ρ hs hm p).1.div_const _
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,
    ←integral_add (hi.const_mul _) (hj.const_mul _)]
  apply integral_congr_ae
  filter_upwards [hs] with s h
  rw [transverse_response h p,add_div,mul_div_assoc,gradient h p]
  generalize (∫ x in Set.Ioo (0:ℝ) 1,log (1+x*‖p‖^2/s)) = I
  generalize (∫ q,extra s p q) = J
  ring

end UV.ScalarRouting
