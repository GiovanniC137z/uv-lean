import UV.BridgeJointCost

/-! No assumption of a density or of independence for the joint law. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ENNReal
namespace UV.Joint

theorem variance_costs : Measurable charge ∧ Measurable logCost := by
  have he : Measurable exponentialIntegral := by
    have h : exponentialIntegral = fun b : ℝ =>
        ∫ t : ℝ, if b < t then exp (-t)/t else 0 := by
      funext b
      rw [exponentialIntegral,← integral_indicator measurableSet_Ioi]
      rfl
    rw [h]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (f:=fun z : ℝ × ℝ => if z.1 < z.2 then exp (-z.2)/z.2 else 0)
    apply Measurable.stronglyMeasurable
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (by fun_prop) measurable_const
  have hf : Measurable F := by unfold F; fun_prop
  have hl : Measurable L := by unfold L; fun_prop
  exact ⟨Measurable.ite (measurableSet_singleton 0) measurable_const hf.ennreal_ofReal,
    Measurable.ite (measurableSet_singleton 0) measurable_const hl.ennreal_ofReal⟩

theorem zero_atom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {b : Ω → ℝ} (hm : Measurable b) (hb : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hz : μ {x | b x = 0} ≠ 0) :
    (∫⁻ x, charge (b x) ∂μ) = ⊤ ∧ (∫⁻ x, logCost (b x) ∂μ) = ⊤ := by
  have hL : ¬ (∫⁻ x, logCost (b x) ∂μ) < ⊤ := by
    intro h
    have he : ∀ᵐ x ∂μ, b x ≠ 0 := by
      filter_upwards [ae_lt_top (variance_costs.2.comp hm) h.ne] with x hx
      intro hv
      simp [Function.comp,logCost,hv] at hx
    apply hz
    simpa only [ae_iff,ne_eq,not_not] using he
  exact ⟨top_unique (not_lt.mp (mt (joint_law_iff μ b hb).mp hL)),top_unique (not_lt.mp hL)⟩

end UV.Joint
