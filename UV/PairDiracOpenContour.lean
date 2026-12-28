import UV.PairDiracContourHeat
import UV.PairDiracDecay

/-! Subtract the zero-eigenvalue kernel before integrating the
bounded open symbol. The remainder costs two Cauchy factors. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {f : ℂ → ℂ} (hf : Frame f)

def openSide (f : ℂ → ℂ) (s : Bool) (p w : ℝ) :=
  f (rim w s)*((rim w s-(p:ℂ))⁻¹-(rim w s)⁻¹)

include hf
theorem open_cont (s : Bool) (p : ℝ) : Continuous (fun w =>
    f (rim w s)/(rim w s-(p:ℂ))) :=
  (hf.1.continuousOn.comp_continuous (rim_cont s)
    (fun w => rim_mem w s)).div ((rim_cont s).sub continuous_const) (fun w => no_zero w s p)

theorem side_integrable (s : Bool) (p : ℝ) : Integrable (openSide f s p) := by
  obtain ⟨C,hc⟩ := hf.2
  have hn : ∀ w,(rim w s) ≠ 0 := fun w => by simpa using no_zero w s 0
  have hi : Integrable (fun w : ℝ => (1+w^2)⁻¹) :=
    Integrable.of_integral_ne_zero (integral_univ_inv_one_add_sq.trans_ne Real.pi_ne_zero)
  have ht : Continuous (openSide f s p) := by
    have hh := (open_cont hf s p).sub (open_cont hf s 0)
    unfold openSide
    simpa only [ofReal_zero,sub_zero,div_eq_mul_inv,← mul_sub] using hh
  refine (((hi.comp_sub_right p).add hi).const_mul (C*‖(p:ℂ)‖)).mono'
    ht.aestronglyMeasurable ?_
  filter_upwards with w
  rw [openSide,inv_sub_inv (no_zero w s p) (hn w),sub_sub_cancel,
    div_eq_mul_inv,norm_mul,norm_mul,norm_inv,norm_mul,mul_inv,
    rim_abs,show ‖rim w s‖⁻¹=ray w by simpa using rim_abs w 0 s]
  have ha : ray (w-p)*ray w≤(1+(w-p)^2)⁻¹+(1+w^2)⁻¹ := by
    rw [←ray_sq,←ray_sq]
    nlinarith [sq_nonneg (ray (w-p)-ray w),sq_nonneg (ray w),sq_nonneg (ray (w-p))]
  rw [←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hc _ (rim_mem w s)) (norm_nonneg _))
    ha (mul_nonneg (ray_pos _).le (ray_pos _).le)
    (mul_nonneg ((norm_nonneg _).trans (hc _ (rim_mem w s))) (norm_nonneg _))

theorem side_open_value (p : ℝ) :
    ((∫ w,openSide f false p w)-(∫ w,openSide f true p w))=
      2*Complex.I*(f p-f 0)*Real.pi := by
  have hc (a : ℝ) : Continuous (boundary f a) :=
    (open_cont hf false a).sub (open_cont hf true a)
  have he (w : ℝ) : boundary f p w-boundary f 0 w =
      openSide f false p w-openSide f true p w := by
    simp only [boundary,openSide,ofReal_zero,sub_zero,div_eq_mul_inv]
    ring
  have ht := (contour_limit hf p).sub (contour_limit hf 0)
  have ha (R : ℝ) :
      (∫ w in -R..R,boundary f p w)-(∫ w in -R..R,boundary f 0 w)=
      ∫ w in -R..R,openSide f false p w-openSide f true p w := by
    rw [← intervalIntegral.integral_sub ((hc p).intervalIntegrable _ _)
      ((hc 0).intervalIntegrable _ _)]
    simp_rw [he]
  simp_rw [ha] at ht
  have hi := (side_integrable hf false p).sub (side_integrable hf true p)
  rw [← integral_sub (side_integrable hf false p) (side_integrable hf true p)]
  refine (tendsto_nhds_unique (intervalIntegral_tendsto_integral hi
    (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot) tendsto_id) ht).trans ?_
  push_cast
  ring

end UV.PairPlane.Diagonal
