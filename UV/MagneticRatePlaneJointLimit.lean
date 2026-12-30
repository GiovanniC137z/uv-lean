import UV.MagneticRatePlaneResult

/-! A short-duration limit with variable field and variable root. The product of field and duration must tend to zero, but the field itself need not converge. The preparation is a fixed operator and may be off diagonal. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

open UV.ThermalPair.Duhamel (NuclearCost)
variable (d : RadialRate) {J : Type*} {C : ℝ} {ρ : NOp}

theorem normalized_error :
    ∃ K : ℝ, 0 < K ∧ ∀ (x b t : ℝ), b ≠ 0 → 0 < t →
      ‖(b^2)⁻¹ • root d x b t - scalarMagneticQuadratic • normalModeHeat t‖ ≤
      (b*t)^2*K := by
  obtain ⟨K,hK,h⟩ := all_fields d
  refine ⟨K,hK,fun x b t hb ht => ?_⟩
  have he : (b^2)⁻¹ • root d x b t - scalarMagneticQuadratic • normalModeHeat t =
      (b^2)⁻¹ • (root d x b t - leading b t) := by
    rw [smul_sub,leading,inv_smul_smul₀ (pow_ne_zero 2 hb)]
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (b^2)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (h x b t ht) (by positivity : 0 ≤ (b^2)⁻¹)).trans_eq
    (by field_simp)

theorem small_time_state (hρ : NuclearCost J ρ C) (hp : ρ.IsPositive) :
    Tendsto (fun t => pairOp hρ (scalarMagneticQuadratic • normalModeHeat t))
      (𝓝[>] 0) (𝓝 (scalarMagneticQuadratic • tr ρ)) := by
  letI := mode_countable
  have hs := prepared_strong_limit (weight_sum hρ) modes.orthonormal.norm_eq_one
    (fun t _ => normalModeHeat_contracts t) normalModeHeat_limit
  rw [state_trace hp]
  apply ((Complex.continuous_ofReal.continuousAt.tendsto.comp hs).const_smul
    scalarMagneticQuadratic).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(pairOp hρ).map_smul_of_tower]
  exact congrArg (fun z : ℂ => scalarMagneticQuadratic • z)
    (state_real_heat hp (show 0 < t from ht)).symm

theorem joint_limit {α : Type*} {l : Filter α} (x b t : α → ℝ)
    (hρ : NuclearCost J ρ C) (hp : ρ.IsPositive)
    (ht : Tendsto t l (𝓝[>] 0)) (hb : ∀ᶠ a in l, b a ≠ 0)
    (hs : Tendsto (fun a => b a * t a) l (𝓝 0)) :
    Tendsto (fun a => ((b a)^2)⁻¹ • tr (ρ * root d (x a) (b a) (t a))) l
      (𝓝 (scalarMagneticQuadratic • tr ρ)) := by
  obtain ⟨K,_,h⟩ := normalized_error d
  let D (a : α) := ((b a)^2)⁻¹ • root d (x a) (b a) (t a) -
    scalarMagneticQuadratic • normalModeHeat (t a)
  have hd : Tendsto D l (𝓝 0) := by
    have hK' : Tendsto (fun a => (b a * t a)^2*K) l (𝓝 0) := by
      simpa using (hs.pow 2).mul_const K
    refine squeeze_zero_norm' ?_ hK'
    filter_upwards [hb,ht.eventually self_mem_nhdsWithin] with a hba hta
    exact h (x a) (b a) (t a) hba hta
  have hl := ((pairOp hρ).continuous.tendsto _).comp hd
  rw [map_zero] at hl
  have hu := hl.add ((small_time_state hρ hp).comp ht)
  rw [zero_add] at hu
  apply hu.congr'
  exact .of_forall fun a => by
    simp only [Function.comp_apply,D,map_sub,sub_add_cancel,(pairOp hρ).map_smul_of_tower]
    rfl

end UV.HorizontalField.Cartesian
