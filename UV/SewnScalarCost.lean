import UV.SewnScalarHarmonic

/-! Positivity, domination and the zero-mass limit of the dimensionless integral.
The constants are fixed before taking the normal-displacement limit. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace UV.SewnScalar

theorem integrable_profile {κ : ℝ} (hk : 0 < κ) (a : ℝ) :
    IntegrableOn (fun v => w (3/2) κ 1 a v * innerCost v) (Ioi 0) := by
  have hj := (joint_integrable hk a).integral_prod_right
  simp only [Function.uncurry,integral_const_mul] at hj
  exact hj

theorem positive_cost {κ : ℝ} (hk : 0 < κ) (a : ℝ) : 0 < cost κ a :=
  positive_integral (integrable_profile hk a)
    (fun _ hv => mul_pos (w_pos _ _ _ _ hv) (inner_positive hv))

private theorem cost_le {κ a v : ℝ} (hv : 0 < v) :
    w (3/2) κ 1 a v * innerCost v ≤ w (3/2) κ 1 0 v * innerCost v := by
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) (by positivity)) (inner_positive hv).le
  linarith [mul_nonneg (sq_nonneg a) hv.le]

theorem bounded_cost {κ : ℝ} (hk : 0 < κ) (a : ℝ) : cost κ a ≤ cost κ 0 := by
  exact integral_mono_ae (integrable_profile hk a) (integrable_profile hk 0)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv => cost_le hv)

theorem continuous_cost {κ : ℝ} (hk : 0 < κ) : Continuous (cost κ) := by
  refine continuous_iff_continuousAt.mpr (fun a => ?_)
  unfold ContinuousAt cost
  apply tendsto_integral_filter_of_dominated_convergence
    (fun v => w (3/2) κ 1 0 v * innerCost v)
    (.of_forall fun a => (integrable_profile hk a).aestronglyMeasurable) _
    (integrable_profile hk 0)
  · exact .of_forall fun v => (show Continuous (fun a => w (3/2) κ 1 a v * innerCost v)
      by unfold w; fun_prop).tendsto a
  refine .of_forall fun b => ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with v hv
  rw [norm_of_nonneg (mul_pos (w_pos _ _ _ _ hv) (inner_positive hv)).le]
  exact cost_le hv

theorem short_limit {κ e : ℝ} (hk : 0 < κ) (he : e ≠ 0) (m : ℝ) :
    let C := 3*e^2*base κ/(2*π)^4
    0 < C ∧ 0 < C*cost κ 0 ∧ Tendsto (fun r => r^5 * sewing κ r m e)
      (𝓝[>] 0) (𝓝 (C * cost κ 0)) := by
  intro C
  have hp : 0 < C := by unfold C base; positivity
  refine ⟨hp,mul_pos hp (positive_cost hk _),?_⟩
  have h : Continuous (fun r => C * cost κ (m*r)) :=
    continuous_const.mul ((continuous_cost hk).comp (continuous_const.mul continuous_id))
  have t := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simp only [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [harmonic_cost hk hr]
  unfold C
  field_simp

end UV.SewnScalar
