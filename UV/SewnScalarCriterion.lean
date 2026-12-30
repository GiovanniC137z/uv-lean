import UV.SewnScalarCost

/-! Shared finite displacement laws. We keep the zero atom explicitly
because the real-valued integral convention sets 0⁻¹ = 0. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ENNReal
namespace UV.SewnScalar

theorem integrable_response {κ r X : ℝ} (hk : 0 < κ) (hr : r ≠ 0) (hx : 0 ≤ X) (m : ℝ) :
    IntegrableOn (fun t => t*carrier m t*normal κ r t*g (t*X)) (Ioi 0) := by
  refine (radial_integrable hk hr m).2.mono' (by unfold normal carrier; fun_prop) ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have h : 0 ≤ t*carrier m t*normal κ r t := by unfold carrier normal; positivity
  rw [norm_of_nonneg (mul_nonneg h (positive _).le)]
  exact mul_le_of_le_one_right h ((bounded (mul_nonneg ht'.le hx)).1.trans (by norm_num))

theorem weighted_criterion (μ : Measure ℝ) [IsFiniteMeasure μ]
    {κ e : ℝ} (hk : 0 < κ) (he : e ≠ 0) (m : ℝ) :
    (μ {0} = 0 ∧ Integrable (fun z => sewing κ |z| m e) μ) ↔
    (μ {0} = 0 ∧ Integrable (fun z : ℝ => (|z|^5)⁻¹) μ) := by
  let C := 3*e^2*base κ/(2*π)^4
  have hC : 0 < C := by unfold C base; positivity
  have hp := positive_cost hk 0
  have hm : Measurable (fun z : ℝ => C*(|z|^5)⁻¹*cost κ (m*|z|)) :=
    (measurable_const.mul ((measurable_id.abs.pow_const 5).inv)).mul
      ((continuous_cost hk).measurable.comp (measurable_const.mul measurable_id.abs))
  have hsub : ∀ᶠ r in 𝓝 (0:ℝ), cost κ 0/2 ≤ cost κ (m*r) := by
    have h : Continuous (fun r => cost κ (m*r)) :=
      (continuous_cost hk).comp (continuous_const.mul continuous_id)
    have h0 : cost κ 0/2 < cost κ (m*0) := by rw [mul_zero]; linarith
    exact (h.tendsto 0).eventually (le_mem_nhds h0)
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp hsub
  refine and_congr_right (fun hz => ?_)
  have eq : (fun z => sewing κ |z| m e) =ᵐ[μ] fun z => C*(|z|^5)⁻¹*cost κ (m*|z|) := by
    filter_upwards [show ∀ᵐ z ∂μ, z ≠ 0 from compl_mem_ae_iff.mpr hz] with z h
    exact harmonic_cost hk (abs_pos.mpr h) m e
  rw [integrable_congr eq]
  constructor
  · intro hi
    refine ((integrable_const ((δ^5)⁻¹)).add
      (hi.div_const (C*(cost κ 0/2)))).mono' ((measurable_id.abs.pow_const 5).inv.aestronglyMeasurable) (.of_forall fun z => ?_)
    have hpz := positive_cost hk (m*|z|)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (|z|^5)⁻¹)]
    simp only [Pi.add_apply]
    rcases lt_or_ge |z| δ with h|h
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ (by positivity),mul_left_comm,mul_assoc C]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (@hδ |z| (by simpa [Real.dist_eq] using h)) (by positivity)) hC.le
    · exact le_add_of_le_of_nonneg
        (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < δ^5) (pow_le_pow_left₀ hd.le h 5)) (by positivity)
  · intro hi
    refine (hi.const_mul (C*cost κ 0)).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
    have hpz := positive_cost hk (m*|z|)
    rw [norm_of_nonneg (by positivity : 0 ≤ C*(|z|^5)⁻¹*cost κ (m*|z|)),mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bounded_cost hk _) hC.le)
      (by positivity)

end UV.SewnScalar
