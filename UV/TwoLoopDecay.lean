import UV.TwoLoopCertificate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Decay of the literal two-loop amplitude and its first two external
Fréchet derivatives. All differentiations and limits pass through the
actual integrable selected-line weight. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace UV

local instance : (cocompact LoopMomentum).IsCountablyGenerated := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inverseDenominatorGradient_decay_bound (u : E) :
    ‖inverseDenominatorGradient u‖ ≤ 2 / (1 + ‖u‖ ^ 2) := by
  rw [inverseDenominatorGradient_norm]
  have hD : 0 < 1 + ‖u‖ ^ 2 := by positivity
  apply (div_le_div_iff₀ (sq_pos_of_pos hD) hD).mpr
  nlinarith [sq_nonneg (‖u‖ - 1/2)]

theorem inverseDenominatorHessian_decay_bound (u : E) :
    ‖inverseDenominatorHessian u‖ ≤ 10 / (1 + ‖u‖ ^ 2) := by
  have hD : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have h1 : ‖(-2 / (1 + ‖u‖ ^ 2) ^ 2 : ℝ) • ContinuousLinearMap.id ℝ E‖ ≤
      2 / (1 + ‖u‖ ^ 2) ^ 2 := by
    rw [norm_smul]
    have hs : ‖(-2 / (1 + ‖u‖ ^ 2) ^ 2 : ℝ)‖ = 2 / (1 + ‖u‖ ^ 2) ^ 2 := by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hD]
      norm_num
    rw [hs]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have h2 : ‖(8 / (1 + ‖u‖ ^ 2) ^ 3 : ℝ) • (innerSL ℝ u).smulRight u‖ ≤
      8 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    exact le_of_eq (by ring)
  calc
    _ ≤ 2 / (1 + ‖u‖ ^ 2) ^ 2 + 8 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3 :=
      (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ _ := by
      apply (le_div_iff₀ hD).mpr
      field_simp
      nlinarith [sq_nonneg ‖u‖, sq_nonneg (‖u‖ ^ 2)]

omit [InnerProductSpace ℝ E] in
theorem inverseDenominator_tendsto_zero [ProperSpace E] :
    Tendsto (inverseDenominator : E → ℝ) (cocompact E) (𝓝 0) := by
  have hp := (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
    (tendsto_norm_cocompact_atTop : Tendsto (norm : E → ℝ) (cocompact E) atTop)
  exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hp)

theorem inverseDenominatorGradient_tendsto_zero [ProperSpace E] :
    Tendsto (inverseDenominatorGradient : E → E) (cocompact E) (𝓝 0) := by
  apply squeeze_zero_norm inverseDenominatorGradient_decay_bound
  simpa only [inverseDenominator, div_eq_mul_inv, mul_zero] using
    (inverseDenominator_tendsto_zero (E := E)).const_mul 2

theorem inverseDenominatorHessian_tendsto_zero [ProperSpace E] :
    Tendsto (inverseDenominatorHessian : E → E →L[ℝ] E) (cocompact E) (𝓝 0) := by
  apply squeeze_zero_norm inverseDenominatorHessian_decay_bound
  simpa only [inverseDenominator, div_eq_mul_inv, mul_zero] using
    (inverseDenominator_tendsto_zero (E := E)).const_mul 10

theorem translatedMomentum_tendsto (k : TwoLoopVariables) :
    Tendsto (fun p : LoopMomentum => k.1 - k.2 + p)
      (cocompact LoopMomentum) (cocompact LoopMomentum) :=
  (Homeomorph.addLeft (k.1-k.2)).isClosedEmbedding.tendsto_cocompact

theorem weightedTwoLoopReal_tendsto_zero (w : TwoLoopVariables → ℝ)
    (hm : Measurable w) (hw : Integrable w (volume.prod volume))
    (hpos : ∀ k, 0 ≤ w k) :
    Tendsto (weightedTwoLoopRealIntegral w) (cocompact LoopMomentum) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.prod volume)
    (F := weightedTwoLoopRealIntegrand w) (f := fun _ => (0 : ℝ)) w
    (Eventually.of_forall fun p => (weightedTwoLoopRealIntegrand_measurable w hm p).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall fun k => show
      ‖weightedTwoLoopRealIntegrand w p k‖ ≤ w k by
        rw [weightedTwoLoopRealIntegrand, Real.norm_of_nonneg
          (div_nonneg (hpos k) (by positivity))]
        exact div_le_self (hpos k) (by nlinarith [sq_nonneg ‖k.1-k.2+p‖])) hw
    (Eventually.of_forall fun k => by
      simpa only [weightedTwoLoopRealIntegrand, inverseDenominator, div_eq_mul_inv, mul_zero]
        using ((inverseDenominator_tendsto_zero (E := LoopMomentum)).comp
          (translatedMomentum_tendsto k)).const_mul (w k))
  simpa only [integral_zero] using h

theorem weightedTwoLoopGradient_tendsto_zero (w : TwoLoopVariables → ℝ)
    (hm : Measurable w) (hw : Integrable w (volume.prod volume))
    (hpos : ∀ k, 0 ≤ w k) :
    Tendsto (weightedTwoLoopGradient w) (cocompact LoopMomentum) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.prod volume)
    (F := twoLoopGradientSample w) (f := fun _ => (0 : LoopMomentum))
    (fun k => inverseDenominatorGradientBound * w k)
    (Eventually.of_forall fun p => (twoLoopGradientSample_measurable w hm p).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall (twoLoopGradientSample_norm_bound w hpos p))
    (hw.const_mul _)
    (Eventually.of_forall fun k => by
      simpa only [twoLoopGradientSample, smul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : LoopMomentum => w k)
          (cocompact LoopMomentum) (𝓝 (w k))).smul
          ((inverseDenominatorGradient_tendsto_zero (E := LoopMomentum)).comp
            (translatedMomentum_tendsto k))))
  simpa only [integral_zero] using h

def twoLoopHessianSample (w : TwoLoopVariables → ℝ) (p : LoopMomentum)
    (k : TwoLoopVariables) : LoopMomentum →L[ℝ] LoopMomentum :=
  w k • inverseDenominatorHessian (k.1-k.2+p)

def weightedTwoLoopHessian (w : TwoLoopVariables → ℝ) (p : LoopMomentum) :
    LoopMomentum →L[ℝ] LoopMomentum :=
  ∫ k, twoLoopHessianSample w p k ∂volume.prod volume

theorem twoLoopHessianSample_measurable (w : TwoLoopVariables → ℝ)
    (hm : Measurable w) (p : LoopMomentum) : Measurable (twoLoopHessianSample w p) := by
  unfold twoLoopHessianSample
  fun_prop

theorem twoLoopHessianSample_norm_bound (w : TwoLoopVariables → ℝ)
    (hpos : ∀ k, 0 ≤ w k) (p : LoopMomentum) (k : TwoLoopVariables) :
    ‖twoLoopHessianSample w p k‖ ≤ 2 * w k := by
  rw [twoLoopHessianSample, norm_smul, Real.norm_of_nonneg (hpos k)]
  exact (mul_le_mul_of_nonneg_left (inverseDenominatorHessian_norm_le _) (hpos k)).trans_eq (by ring)

theorem twoLoopGradientSample_hasFDerivAt (w : TwoLoopVariables → ℝ)
    (p : LoopMomentum) (k : TwoLoopVariables) :
    HasFDerivAt (fun q => twoLoopGradientSample w q k) (twoLoopHessianSample w p k) p := by
  have hs : HasFDerivAt (fun q : LoopMomentum => k.1-k.2+q)
      (ContinuousLinearMap.id ℝ LoopMomentum) p := (hasFDerivAt_id p).const_add _
  simpa only [twoLoopGradientSample, twoLoopHessianSample, ContinuousLinearMap.comp_id] using
    ((inverseDenominatorGradient_hasFDerivAt (k.1-k.2+p)).comp p hs).const_smul (w k)

theorem weightedTwoLoopGradient_hasFDerivAt (w : TwoLoopVariables → ℝ)
    (hm : Measurable w) (hw : Integrable w (volume.prod volume))
    (hpos : ∀ k, 0 ≤ w k) (p : LoopMomentum) :
    HasFDerivAt (weightedTwoLoopGradient w) (weightedTwoLoopHessian w p) p := by
  obtain ⟨_, hd⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := twoLoopGradientSample w) (x₀ := p) (ε := 1)
    (bound := fun k => 2 * w k) (F' := twoLoopHessianSample w p) zero_lt_one
    (fun q _ => (twoLoopGradientSample_measurable w hm q).aestronglyMeasurable)
    (twoLoopGradientSample_integrable w hm hw hpos p)
    (twoLoopHessianSample_measurable w hm p).aestronglyMeasurable
    (Eventually.of_forall fun k q _ => by
      convert twoLoopGradientSample_difference_bound w hpos q p k using 1; ring)
    (hw.const_mul _) (Eventually.of_forall (twoLoopGradientSample_hasFDerivAt w p))
  exact hd

theorem weightedTwoLoopHessian_tendsto_zero (w : TwoLoopVariables → ℝ)
    (hm : Measurable w) (hw : Integrable w (volume.prod volume))
    (hpos : ∀ k, 0 ≤ w k) :
    Tendsto (weightedTwoLoopHessian w) (cocompact LoopMomentum) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.prod volume)
    (F := twoLoopHessianSample w) (f := fun _ => (0 : LoopMomentum →L[ℝ] LoopMomentum))
    (fun k => 2 * w k)
    (Eventually.of_forall fun p => (twoLoopHessianSample_measurable w hm p).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall (twoLoopHessianSample_norm_bound w hpos p))
    (hw.const_mul _)
    (Eventually.of_forall fun k => by
      simpa only [twoLoopHessianSample, smul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : LoopMomentum => w k)
          (cocompact LoopMomentum) (𝓝 (w k))).smul
          ((inverseDenominatorHessian_tendsto_zero (E := LoopMomentum)).comp
            (translatedMomentum_tendsto k))))
  simpa only [integral_zero] using h

theorem twoLoopRealAmplitude_tendsto_zero :
    Tendsto twoLoopRealAmplitude (cocompact LoopMomentum) (𝓝 0) :=
  weightedTwoLoopReal_tendsto_zero _ twoLoopSelectedWeight_measurable
    twoLoopSelectedWeight_integrable twoLoopSelectedWeight_nonneg

theorem twoLoopRealAmplitude_gradient_tendsto_zero :
    Tendsto (gradient twoLoopRealAmplitude) (cocompact LoopMomentum) (𝓝 0) := by
  have he : gradient twoLoopRealAmplitude = weightedTwoLoopGradient twoLoopSelectedWeight :=
    funext fun p => (twoLoopRealAmplitude_hasGradientAt p).gradient
  rw [he]
  exact weightedTwoLoopGradient_tendsto_zero _ twoLoopSelectedWeight_measurable
    twoLoopSelectedWeight_integrable twoLoopSelectedWeight_nonneg

theorem twoLoopRealAmplitude_fderiv_tendsto_zero :
    Tendsto (fderiv ℝ twoLoopRealAmplitude) (cocompact LoopMomentum) (𝓝 0) := by
  have h := twoLoopDual.continuous.continuousAt.tendsto.comp
    (weightedTwoLoopGradient_tendsto_zero _ twoLoopSelectedWeight_measurable
      twoLoopSelectedWeight_integrable twoLoopSelectedWeight_nonneg)
  have he : fderiv ℝ twoLoopRealAmplitude = fun p =>
      twoLoopDual (weightedTwoLoopGradient twoLoopSelectedWeight p) :=
    funext fun p => (twoLoopRealAmplitude_hasGradientAt p).hasFDerivAt.fderiv
  rw [he]
  simpa only [Function.comp_def, map_zero] using h

theorem twoLoopRealAmplitude_second_fderiv_tendsto_zero :
    Tendsto (fderiv ℝ (fderiv ℝ twoLoopRealAmplitude))
      (cocompact LoopMomentum) (𝓝 0) := by
  have he : fderiv ℝ twoLoopRealAmplitude = fun p =>
      twoLoopDual (weightedTwoLoopGradient twoLoopSelectedWeight p) :=
    funext fun p => (twoLoopRealAmplitude_hasGradientAt p).hasFDerivAt.fderiv
  have he2 : fderiv ℝ (fderiv ℝ twoLoopRealAmplitude) = fun p =>
      twoLoopDual.comp (weightedTwoLoopHessian twoLoopSelectedWeight p) := by
    funext p
    rw [he]
    exact (twoLoopDual.hasFDerivAt.comp p (weightedTwoLoopGradient_hasFDerivAt _
      twoLoopSelectedWeight_measurable twoLoopSelectedWeight_integrable
      twoLoopSelectedWeight_nonneg p)).fderiv
  rw [he2]
  have hH := weightedTwoLoopHessian_tendsto_zero _ twoLoopSelectedWeight_measurable
    twoLoopSelectedWeight_integrable twoLoopSelectedWeight_nonneg
  have hc : Continuous (fun h : LoopMomentum →L[ℝ] LoopMomentum => twoLoopDual.comp h) :=
    continuous_id.const_clm_comp twoLoopDual
  simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using
    hc.continuousAt.tendsto.comp hH

end UV
