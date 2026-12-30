import UV.AxialTip

/-! Finite-energy tip closure includes constant continuation. Compact truncation has exact energy g²/R and vanishing change in the original metric norm. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.HolonomyBoundary

open UV.RoughCurvature UV.ExpandedNormalWord UV.AbsoluteContinuity
variable {b r t a : ℝ} {v : ℝ → ℝ}

variable {R : ℝ}

def metricError (g R r : ℝ) := r^4*(g*tent R (collarDepth r)-g)^2

theorem metric_limit (g : ℝ) :
    Tendsto (fun R => ∫ r in Ioo (0:ℝ) 1,metricError g R r) atTop (𝓝 0) := by
  have hi : IntegrableOn (fun _ => g^2) (Ioo (0:ℝ) 1) := integrableOn_const (by simp [Real.volume_Ioo])
  have hM (R : ℝ) : Measurable (metricError g R) := by
    unfold metricError tent collarDepth
    fun_prop
  have hb (R : ℝ) : ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) 1), ‖metricError g R r‖ ≤ g^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have ht : 0≤tent R (collarDepth r) := le_max_left _ _
    have ht1 : tent R (collarDepth r) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    rw [metricError,Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_sub_one,mul_pow]
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ hr.1.le hr.2.le)).trans (mul_le_of_le_one_right (by positivity)
        (by nlinarith only [ht,ht1]))
  have he (r : ℝ) : Tendsto (fun R => metricError g R r) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (collarDepth r),eventually_gt_atTop (0:ℝ)] with R hr hR
    simp [metricError,tent_full hR hr]
  have hh := tendsto_integral_filter_of_dominated_convergence
    (F:=fun R r => metricError g R r) (f:=fun _ => 0)
    (bound:=fun _ => g^2) (.of_forall fun R => (hM R).aestronglyMeasurable)
    (.of_forall hb) hi (.of_forall he)
  simpa only [integral_zero] using hh

theorem truncation (g : ℝ) (hR : 0<R) :
    let w := fun z => g*tent R z
    Admitted 0 w ∧ w 0=g ∧ (∀ z≥2*R,w z=0) ∧
      original 0 (w ∘ collarDepth) = ENNReal.ofReal (g^2/R) := by
  intro w
  have h := tent_deriv hR g
  have hI : IntegrableOn (fun _ => g^2/R^2) (Ioo R (2*R)) := integrableOn_const (by simp [Real.volume_Ioo])
  have ht : IntegrableOn (density 0 w) (Ioi 0) :=
    (hI.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun_ae (ae_restrict_of_ae h.symm)
  have had : Admitted 0 w := ⟨fun t _ =>
    ((LipschitzWith.const g).lipschitzOnWith.absolutelyContinuousOnInterval).fun_mul (tent_ac _ _),ht⟩
  refine ⟨had,by simp [w,tent_full hR hR.le],fun z hz => by simp [w,tent_empty hR hz],?_⟩
  rw [coordinate,action_eq had,setIntegral_congr_ae measurableSet_Ioi
    (h.mono fun z he _ => he),setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hR.le)),setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith : R≤2*R),smul_eq_mul]
  congr 1
  field_simp
  ring

end UV.HolonomyBoundary
