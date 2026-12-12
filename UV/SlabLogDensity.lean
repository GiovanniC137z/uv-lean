import UV.SlabLogSeries
noncomputable section
namespace UV.SlabLog
open MeasureTheory Set Real

/-- One real transverse component, including the factor 1/2. -/
def halfLog (r : ℝ) := log (1-((cosh r)⁻¹)^2)/2

theorem half_eq {r : ℝ} (hr : 0 < r) :
    halfLog r = log (1-exp (-2*r)) - log (1+exp (-2*r)) := by
  have hc := cosh_pos r
  have h : 1-((cosh r)⁻¹)^2 = (sinh r/cosh r)^2 := by
    rw [div_pow,inv_pow,← one_div]
    field_simp
    linarith [cosh_sq_sub_sinh_sq r]
  have hi : 1-exp (-2*r) > 0 := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have he : sinh r/cosh r = (1-exp (-2*r))/(1+exp (-2*r)) := by
    have he' : exp (-2*r) = exp (-r)/exp r := by rw [← Real.exp_sub]; congr 1; ring
    rw [sinh_eq,cosh_eq,he']
    field_simp
  rw [halfLog,h,he,Real.log_pow,Real.log_div hi.ne' (by positivity)]
  norm_num

theorem half_radial :
    (∫ r : ℝ in Ioi 0, r^3 * halfLog r) = -(93/128:ℝ)*(riemannZeta 5).re := by
  have he : (∫ r : ℝ in Ioi 0, r^3 * halfLog r) =
      ∫ r : ℝ in Ioi 0, r^3*log (1-exp (-2*r)) - r^3*log (1+exp (-2*r)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [half_eq (mem_Ioi.mp hr),mul_sub]
  rw [he,integral_sub bose_int fermi_int,bose_log,curvature_fermi_log_radial]
  ring

variable {ℓ : ℝ}

theorem half_scale (hℓ : 0 < ℓ) :
    (∫ r : ℝ in Ioi 0, r^3 * halfLog (ℓ*r)) = (-(93/128:ℝ)*(riemannZeta 5).re)/ℓ^4 := by
  have h := integral_comp_mul_left_Ioi (fun r => r^3 * halfLog r) 0 hℓ
  simp only [mul_zero,smul_eq_mul,half_radial] at h
  simp only [mul_pow,mul_assoc,integral_const_mul] at h
  rw [eq_div_iff (by positivity)]
  field_simp at h
  linear_combination h/128

theorem slab_density (hℓ : 0 < ℓ) :
    (∫ Q : ScalarMomentum, halfLog (ℓ*‖Q‖)) / (2*π)^4 =
      -(93*(riemannZeta 5).re)/(1024*π^2*ℓ^4) := by
  rw [integral_fun_norm_addHaar (E:=ScalarMomentum) volume (fun r => halfLog (ℓ*r)),
    fourDimensional_unitBall_volume]
  simp only [ScalarMomentum,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,half_scale hℓ]
  field_simp
  ring

theorem slab_integrable (hℓ : 0 < ℓ) :
    Integrable (fun Q : ScalarMomentum => halfLog (ℓ*‖Q‖)) := by
  by_contra hn
  have h := slab_density hℓ
  rw [integral_undef hn,zero_div] at h
  have := zeta_pos
  have hf : -(93*(riemannZeta 5).re)/(1024*π^2*ℓ^4) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  exact hf.ne h.symm

end UV.SlabLog
