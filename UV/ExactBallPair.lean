import UV.MeasuredFinishPair
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory Metric
open RestShell DiracTransfer

theorem radius_moment : (∫ w : BallSpace, ‖w‖^2 ∂shell) = 248/250 := by
  have hr := integral_fun_norm_addHaar (volume : Measure BallSpace)
    ((Iio (1:ℝ)).indicator (fun r => r^2))
  simp only [BallSpace,WilsonBallSpace,finrank_euclideanSpace_fin,Nat.reduceSub,
    nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul] at hr
  have h1 : (fun x : BallSpace => (Iio (1:ℝ)).indicator (fun r => r^2) ‖x‖) =
      (ball (0:BallSpace) 1).indicator (fun x => ‖x‖^2) := by
    ext x
    simp [Set.indicator,Metric.mem_ball]
  have h2 : (fun y : ℝ => y^247 * (Iio (1:ℝ)).indicator (fun r => r^2) y) =
      (Iio (1:ℝ)).indicator (fun y => y^249) := by
    ext y
    by_cases h : y ∈ Iio (1:ℝ) <;> simp [h,←pow_add]
  rw [h1,integral_indicator measurableSet_ball,h2,setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    integral_pow] at hr
  have hv : 0 < (volume : Measure BallSpace).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_ne_top
  rw [shell,wilsonBallMeasure,ProbabilityTheory.cond,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,hr]
  norm_num
  unfold Measure.real at hv ⊢
  field_simp
  ring

theorem mark_sharp (y : ℝ) : 1-y^2/500 ≤ ballMark y := by
  let f := fun (i : Fin 248) (w : BallSpace) => cos (y*w i)
  have hi (i) : Integrable (f i) shell := by
    apply (integrable_const 1).mono' (show Continuous (f i) by unfold f; fun_prop).aestronglyMeasurable
    filter_upwards with w
    exact (Real.norm_eq_abs _).trans_le (abs_cos_le_one _)
  have he (i) : (∫ w, f i w ∂shell)=ballMark y := by
    rw [ballMark,normal_shell_characteristic_radial
      (p:=EuclideanSpace.single (0:Fin 248) y) (q:=EuclideanSpace.single i y)
      (by simp [EuclideanSpace.norm_single]),normal_shell_axis_cosine]
  have hw : ∀ᵐ w ∂shell, ‖w‖<1 := by
    simpa [Metric.mem_ball] using (ae_cond_mem (μ:=(volume : Measure BallSpace))
      (s:=Metric.ball (0:BallSpace) 1) measurableSet_ball)

  have hi2 : Integrable (fun w : BallSpace => ‖w‖^2) shell := by
    apply (integrable_const 1).mono' (by fun_prop)
    filter_upwards [hw] with w hw'
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg w]
  have h : (∫ w : BallSpace, (248-y^2/2*‖w‖^2) ∂shell) ≤ ∫ w, ∑ i, f i w ∂shell := by
    apply integral_mono ((integrable_const _).sub (hi2.const_mul _)) (integrable_finset_sum _ (fun i _ => hi i))
    intro w
    refine le_trans (b:=∑ i : Fin 248, (1-(y*w i)^2/2)) ?_
      (Finset.sum_le_sum fun i _ => one_sub_sq_div_two_le_cos)
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,mul_pow,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_div,←Finset.mul_sum]
    norm_num
    ring_nf
    exact le_rfl
  rw [integral_finset_sum _ (fun i _ => hi i),integral_sub (integrable_const _) (hi2.const_mul _),
    integral_const_mul,radius_moment] at h
  simp [he] at h
  linarith

end UV.MeasuredFinish
