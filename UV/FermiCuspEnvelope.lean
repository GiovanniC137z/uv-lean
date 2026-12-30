import UV.FermiCuspTail

/-! Short time uses the winding estimate and a single elementary
Gaussian. Long time uses the uniform Fourier gap. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace UV.Length

def cushion (h t : ℝ) := if t ≤ 1 then
  exp 1 * (slopeCap h 1*errorBound h t) + 1/(2*√π)*(2/h^2)*t^(-(1/2):ℝ)
  else 1/(2*√π)*(∑' n, priceGap h n)*t^(-(3/2):ℝ)

theorem cushion_int {h : ℝ} (hh : 0 < h) : IntegrableOn (cushion h) (Ioi 0) := by
  rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have hs : IntegrableOn (fun t : ℝ => t^(-(1/2):ℝ)) (Ioc 0 1) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num))
    have he := ((error_int hh).mono_set (Ioc_subset_Ioi_self (b:=(1:ℝ))))
    refine IntegrableOn.congr_fun (((he.const_mul (slopeCap h 1)).const_mul (exp 1)).add
      (hs.const_mul (1/(2*√π)*(2/h^2)))) (fun t ht => ?_) measurableSet_Ioc
    simp only [Pi.add_apply,cushion,if_pos ht.2]
  refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (a:=(-(3/2):ℝ)) (by norm_num) zero_lt_one).const_mul
    (1/(2*√π)*(∑' n, priceGap h n))) (fun t ht => ?_) measurableSet_Ioi
  simp only [cushion,if_neg (not_le.mpr (show 1 < t from ht))]

theorem residual_bound {h t l θ : ℝ} (hh : 0 < h) (hl : 0 < l) (ht : 0 < t)
    (hθ : θ ∈ Ioo (-1:ℝ) 1) : ‖residualD h l θ t‖ ≤ l*cushion h t := by
  unfold cushion
  split
  next ht1 =>
    have e : heatD wave1 h l 0 θ t = exp t * heatD wave1 h l 1 θ t := by
      unfold heatD
      simp only [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_mul,exp_zero,one_pow,neg_one_mul,
        mul_one,mul_assoc]
      rw [mul_left_comm (exp t),←mul_assoc (exp t),←exp_add,add_neg_cancel,exp_zero,one_mul]
    have b : ‖heatD wave1 h l 0 θ t‖ ≤ l * (exp 1 * (slopeCap h 1*errorBound h t)) := by
      rw [e,norm_mul,norm_of_nonneg (exp_pos t).le,mul_left_comm l]
      exact mul_le_mul (exp_le_exp.mpr ht1)
        (heatD_bound hh hl zero_lt_one ht θ wave1 (waves hh ht θ).2.2.1)
        (norm_nonneg _) (exp_pos 1).le
    rw [residualD,mul_add]
    refine (norm_sub_le _ _).trans (add_le_add b ?_)
    have bz : ‖modeD h t 0 θ‖ ≤ 2*t/h^2 := by
      simp only [modeD,mode_zero,Pi.zero_apply,Int.cast_zero,mul_zero,zero_add,norm_mul,norm_div,
        norm_of_nonneg (exp_pos _).le,norm_neg,norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        norm_of_nonneg ht.le,norm_of_nonneg (sq_nonneg h),norm_eq_abs]
      refine (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.le))).trans ?_
      exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨hθ.1.le,hθ.2.le⟩)
    rw [norm_mul,norm_of_nonneg (density_bound hl ht).1]
    refine (mul_le_mul (density_prefactor hl ht) bz (norm_nonneg _)
      (by unfold prefactor; positivity)).trans_eq ?_
    unfold prefactor
    rw [show (-(1/2):ℝ) = -(3/2)+1 by norm_num, rpow_add ht,rpow_one]
    ring
  next ht1 =>
    refine (residual_long hh hl (le_of_not_ge ht1) hθ).trans_eq ?_
    unfold prefactor
    ring

end UV.Length
