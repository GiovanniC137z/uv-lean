import UV.MagneticRateHeat
import UV.ExpandedRadialOperatorHeatConstruction

/-! Graph of the generator of the normal heat at zero. Membership is
equivalent to the complete mode equation with a square-summable image.
The converse rules out an implicit restriction to finite-mode vectors. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open UV.ExpandedRadialOperator
open private negative_identity_multiplier from UV.ExpandedRadialOperatorHeatConstruction

def normalGraph (v w : ModeSpace) : Prop :=
  ∀ i, w i=(modeRate i:ℂ)*v i

theorem mode_slope {v w : ModeSpace} (h : normalGraph v w) :
    Tendsto (fun t : ℝ => t⁻¹ • (normalModeHeat t v - v)) (𝓝[>] 0) (𝓝 (-w)) := by
  let a (t : ℝ) (i : ModeIndex) : ℂ := normalizedHeatSlope (modeRate i) t
  have ha (t : ℝ) (i : ModeIndex) : ‖a t i‖ ≤ 1 := by
    simpa only [a,Complex.norm_real,Real.norm_eq_abs] using normalizedHeatSlope_bound (modeRate_pos i) t
  have hl (i : ModeIndex) : Tendsto (fun t => a t i) (𝓝[>] (0:ℝ)) (𝓝 (-1 : ℂ)) := by
    have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (normalizedHeatSlope_tendsto (modeRate_pos i))
    simpa only [a,Function.comp_def,Complex.ofReal_neg,Complex.ofReal_one] using hi
  have hm := spectralMultiplier_tendsto modes a (fun _ => (-1:ℂ)) ha
    (fun _ => by norm_num) hl w
  rw [negative_identity_multiplier] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0<t at ht
  apply modes.repr.injective
  apply lp.ext
  funext i
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,map_sub,lp.coeFn_sub,Pi.sub_apply,spectralMultiplier_repr]
  change a t i*w i= (↑(t⁻¹):ℂ)*((normalModeHeat t v) i-v i)
  rw [h,normalModeHeat_entry ht.le]
  simp only [a,normalizedHeatSlope,if_pos ht,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_inv]
  field_simp [ht.ne',(modeRate_pos i).ne'] <;> ring

theorem mode_derivative (v w : ModeSpace) :
    HasDerivWithinAt (fun t => normalModeHeat t v) (-w) (Ioi 0) 0 ↔ normalGraph v w := by
  constructor
  · intro h i
    let P := (innerSL ℂ (modes i)).restrictScalars ℝ
    have he (u : ModeSpace) : P u=u i := by
      change ⟪modes i,u⟫_ℂ=u i
      rw [←modes.repr_apply_apply]
      rfl
    have hv : HasDerivWithinAt (fun t : ℝ => exp (-(t*modeRate i)) • v i)
        (-modeRate i • v i) (Ioi 0) 0 := by
      have he' : HasDerivAt (fun t : ℝ => exp (-(t*modeRate i))) (-modeRate i) 0 := by
        convert (((hasDerivAt_id (0:ℝ)).mul_const (modeRate i)).neg.exp) using 1
        simp
      exact (he'.smul_const _).hasDerivWithinAt
    have hh : HasDerivWithinAt (fun t : ℝ => P (normalModeHeat t v)) (-modeRate i • v i)
        (Ioi 0) 0 := by
      apply hv.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [he,normalModeHeat_entry (le_of_lt ht),Complex.real_smul]
      simp [he,heat_zero]
    have hp := P.hasFDerivAt.comp_hasDerivWithinAt 0 h
    have hd := tendsto_nhds_unique
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hp)
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp hh)
    change P (-w)=_ at hd
    rw [map_neg,he,neg_smul,neg_inj,Complex.real_smul] at hd
    exact hd
  intro h
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply (mode_slope h).congr'
  filter_upwards [] with t
  rw [slope_def_module,sub_zero,heat_zero,ContinuousLinearMap.one_apply]

end UV.HorizontalField
