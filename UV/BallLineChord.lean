import UV.ContinueFiveBallPoisson

noncomputable section
namespace UV.RestShell
open Set Metric Real MeasureTheory Filter
open scoped Topology


open private normalBallSplit normal_ball_split_preserving normal_ball_split_inverse from UV.ContinueNormalBallSlice

theorem oscillatory_interval {a : ℝ} (ha : 0<a) {b : ℝ} (hb : 0≤b) :
    ‖∫ t in Ioo (-b) b,cos (a*t)‖ ≤ 2/a := by
  have d (t : ℝ) (_ : t∈uIcc (-b) b) :
      HasDerivAt (fun t => sin (a*t)/a) (cos (a*t)) t := by
    convert (((hasDerivAt_id' t).const_mul a).sin.div_const a) using 1
    field_simp
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith : -b≤b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous
      fun t => cos (a*t)).intervalIntegrable ..),←sub_div,norm_div,Real.norm_of_nonneg ha.le]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (by simp only [Real.norm_eq_abs];linarith [abs_sin_le_one (a*b), abs_sin_le_one (a* -b)])) ha.le

theorem section_bound (n : ℕ) {a : ℝ} (ha : 0<a) :
    ‖∫ x in ball (0:NormalBall (n+1)) 1,cos (a*x 0)‖ ≤
    2/a * volume.real (ball (0:NormalBall n) 1) := by
  let A := ball (0:NormalBall (n+1)) 1
  let f := fun x : NormalBall (n+1) => cos (a*x 0)
  let g := A.indicator f
  have hf : Continuous f := by unfold f;fun_prop
  have hi : Integrable g := (integrable_indicator_iff measurableSet_ball).mpr
    ((hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)
  let e := normalBallSplit n
  have he := (normal_ball_split_preserving n).symm e
  rw [←integral_indicator measurableSet_ball]
  change ‖∫ x,g x‖ ≤ _
  rw [←he.integral_comp e.symm.measurableEmbedding g,Measure.volume_eq_prod ℝ (NormalBall n),
    integral_prod_symm (fun z => g (e.symm z)) (he.integrable_comp_of_integrable hi)]
  let B := ball (0:NormalBall n) 1
  let k := B.indicator fun _ => 2/a
  have ik : Integrable k := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  apply (norm_integral_le_of_norm_le ik _).trans_eq
  · rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_comm]
  filter_upwards with y
  simp only [e,normal_ball_split_inverse]
  by_cases hy : y∈B
  · rw [show k y=2/a from indicator_of_mem hy _]
    let b := sqrt (1-‖y‖^2)
    have hh : ‖y‖<1 := by simpa [B] using hy
    suffices (fun t => g (normalBallJoin t y))=(Ioo (-b) b).indicator (fun t => cos (a*t)) by
      rw [this,integral_indicator measurableSet_Ioo]
      exact oscillatory_interval ha (sqrt_nonneg _)
    ext t
    have h : normalBallJoin t y ∈ A ↔ t∈Ioo (-b) b := by
      simp only [A,mem_ball,dist_zero_right,mem_Ioo,←abs_lt,b,
        Real.lt_sqrt (abs_nonneg _),sq_abs]
      constructor <;> intro ht <;> nlinarith [normal_ball_join_norm t y,norm_nonneg (normalBallJoin t y)]
    by_cases u : t∈Ioo (-b) b
    · rw [indicator_of_mem u,show g _ = _ from indicator_of_mem (h.mpr u) f]
      rfl
    · rw [indicator_of_notMem u,show g _ = 0 from indicator_of_notMem (mt h.mp u) f]
  · have hh : 1≤‖y‖ := by simpa [B] using hy
    have z (t : ℝ) : g (normalBallJoin t y)=0 := by
      apply indicator_of_notMem
      simp only [A,mem_ball,dist_zero_right,not_lt]
      nlinarith [normal_ball_join_norm t y,sq_nonneg t,norm_nonneg (normalBallJoin t y)]
    simp [z,k,hy]

end UV.RestShell
