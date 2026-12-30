import UV.SewnOverlapGaussian
import UV.ContinueSewnFlagSchwinger

/-! Exact residual-moment identity with positive extended integrals, including
singular displacement laws and infinite moments. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace UV.SewnOverlap
open UV.SewnFlags
open private routed_line_schwinger from UV.ContinueSewnFlagSchwinger
set_option maxHeartbeats 950000

variable {d : ℕ} (μ : Measure (Space d)) [IsFiniteMeasure μ]
  {s t : ℝ}

private theorem scale_constant (d : ℕ) (ht : 0 < t) :
    (π/t)^((d:ℝ)/2) / (2*π)^d = (4*π)^(-((d:ℝ)/2)) * t^(-((d:ℝ)/2)) := by
  have h : (2*π)^d = ((2*π)^2)^((d:ℝ)/2) := by
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(2:ℕ):ℝ)*((d:ℝ)/2) = d by push_cast; ring,
      Real.rpow_natCast]
  rw [h,← Real.div_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) ht.le,
    Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity)]
  congr 1
  field_simp
  ring

private def joint (μ : Measure (Space d)) (s t : ℝ) (k : Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖charFun μ k‖^2 / ((2*π)^d * Gamma s)) *
    ENNReal.ofReal (t^(s-1)*exp (-((1+‖k‖^2)*t)))

omit [IsFiniteMeasure μ] in
private theorem momentum_slice (hs : 0 < s) (k : Space d) :
    ENNReal.ofReal (‖charFun μ k‖^2 / (1+‖k‖^2)^s / (2*π)^d) =
      ∫⁻ t in Ioi 0, joint μ s t k := by
  have hΓ := Gamma_pos_of_pos hs
  have hp : 0 < 1+‖k‖^2 := by positivity
  unfold joint
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    routed_line_schwinger hs hp,← ENNReal.ofReal_mul (by positivity),Real.rpow_neg hp.le]
  congr 1
  field_simp

private theorem time_slice (hs : 0 < s) (ht : 0 < t) :
    (∫⁻ k, joint μ s t k) =
    ENNReal.ofReal (1 / ((4*π)^((d:ℝ)/2) * Gamma s)) *
      ENNReal.ofReal (t^(s-1-(d:ℝ)/2) * exp (-t) * overlap μ t) := by
  have hΓ := Gamma_pos_of_pos hs
  let w := t^(s-1)*exp (-t)/((2*π)^d*Gamma s)
  have hw : 0 ≤ w := by unfold w; positivity
  have eq (k) : joint μ s t k =
      ENNReal.ofReal w * ENNReal.ofReal (heat t k * ‖charFun μ k‖^2) := by
    unfold joint heat w
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hw,
      show -((1+‖k‖^2)*t) = -t + -t * ‖k‖^2 by ring,Real.exp_add]
    unfold w
    congr 1
    ring
  have h0 : 0 ≤ᵐ[volume] fun k : Space d => heat t k * ‖charFun μ k‖^2 :=
    ae_of_all _ fun _ => mul_nonneg (exp_pos _).le (sq_nonneg _)
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (paired_integrable μ ht) h0, paired_integral μ ht,
      ← ENNReal.ofReal_mul hw,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold w
  rw [Real.rpow_sub ht (s-1) ((d:ℝ)/2),div_eq_mul_inv (t^(s-1)),← Real.rpow_neg ht.le]
  calc
    _ = ((π/t)^((d:ℝ)/2) / (2*π)^d) * (t^(s-1)*exp (-t) * overlap μ t/Gamma s) := by ring
    _ = _ := by
      rw [scale_constant d ht,Real.rpow_neg (by positivity : 0≤4*π)]
      ring

/-- A nonnegative Tonelli swap and the paired Fourier calculation give
both sides in the same extended reals. No finite moment is assumed. -/
theorem residual_moment (hs : 0 < s) :
    (∫⁻ k, ENNReal.ofReal (‖charFun μ k‖^2 / (1+‖k‖^2)^s / (2*π)^d)) =
    ENNReal.ofReal (1 / ((4*π)^((d:ℝ)/2) * Gamma s)) *
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t^(s-1-(d:ℝ)/2) * exp (-t) * overlap μ t) := by
  have hm : Measurable (fun p : ℝ × Space d => joint μ s p.1 p.2) := by
    unfold joint
    fun_prop
  simp_rw [momentum_slice μ hs]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_lintegral_swap (μ:=volume.restrict (Ioi 0)) (ν:=volume)
    hm.aemeasurable).symm.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using time_slice μ hs ht

end UV.SewnOverlap
