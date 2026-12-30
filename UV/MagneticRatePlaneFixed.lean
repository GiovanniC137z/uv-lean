import UV.MagneticRatePlaneJointLimit

/-! A consequence for the actual, unexpanded heat loss at each fixed nonzero field. The positive trace-class preparation is held fixed. This does not assert the same short-time limit for the unweighted trace. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

open UV.ThermalPair.Duhamel (NuclearCost)
variable (d : RadialRate) {J : Type*} {C b : ℝ} {ρ : NOp}

theorem fixed_field (x : ℝ) (b : ℝ) (hρ : NuclearCost J ρ C) (hp : ρ.IsPositive) :
    Tendsto (fun t => tr (ρ * root d x b t)) (𝓝[>] 0)
      (𝓝 ((b^2 * scalarMagneticQuadratic) • tr ρ)) := by
  by_cases hb : b = 0
  · subst b
    simp [root,tr,entry]
  have ht : Tendsto (fun t : ℝ => b*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul b
  have h := joint_limit d (fun _ => x) (fun _ => b) id hρ hp tendsto_id
    (.of_forall fun _ => hb) ht
  rw [mul_smul]
  apply (h.const_smul (b^2)).congr'
  filter_upwards with t
  rw [←mul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hb),one_smul]
  rfl

theorem fixed_divergence (x : ℝ) (hb : b ≠ 0)
    (hρ : NuclearCost J ρ C) (hp : ρ.IsPositive) (hn : ρ ≠ 0)
    {T : ℝ} (hT : 0 < T) :
    ¬ IntegrableOn (fun t => t⁻¹ • tr (ρ * root d x b t)) (Ioc 0 T) := by
  have hq : 0 < scalarMagneticQuadratic := by unfold scalarMagneticQuadratic;positivity
  have hc := (state_logarithm hρ hp hn hT).1
  have h := Complex.continuous_re.continuousAt.tendsto.comp (fixed_field d x b hρ hp)
  have he : 0 < ((b^2 * scalarMagneticQuadratic) • tr ρ).re := by
    simpa only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using mul_pos (mul_pos (sq_pos_of_ne_zero hb) hq) hc
  have hu := normalProperTime_not_integrable_of_positive_limit
    (F := fun t => (tr (ρ * root d x b t)).re) (α := 0) le_rfl he hT
    (by simpa using h)
  intro hi
  apply hu
  have hr : Integrable (fun t => (t⁻¹ • tr (ρ * root d x b t)).re)
      (volume.restrict (Ioc 0 T)) := (show Integrable _ _ from hi).re
  simpa only [IntegrableOn,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,div_eq_inv_mul] using hr

end UV.HorizontalField.Cartesian
