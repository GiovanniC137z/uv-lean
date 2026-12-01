import UV.ContinuationSewingDifference
import UV.NeutralTipInstantForm

/-! The charge-squared finite differences of a positive Laplace response.
All steps approach zero from the physical (positive) side. -/
noncomputable section
namespace UV.ClosedReturn
open MeasureTheory Real UV.RevisionSpectrum UV.ContinuationSewing Filter Set
open scoped Topology ENNReal
open private UV.NeutralTipCharge.spectralQuotient UV.NeutralTipCharge.scalar_spectral_limit from UV.NeutralTipInstantForm
variable {Ω : Type*} [MeasurableSpace Ω]

def positiveTransform (μ : Measure Ω) (W Y : Ω → ℝ) (u : ℝ) : ℝ :=
  ∫ ω, W ω * exp (-(u*Y ω)) ∂μ

private theorem diff_exp (h w y : ℝ) (n : ℕ) (u : ℝ) :
    reciprocalDiff h n (fun x => w*exp (-(x*y))) u =
      w*exp (-(u*y))*(1-exp (-(h*y)))^n := by
  induction n generalizing u with
  | zero => simp [reciprocalDiff]
  | succ n ih =>
    simp only [reciprocalDiff,ih,add_mul,neg_add,exp_add,pow_succ]
    ring

/-- All samples of the positive transform are finite, and the normalized
alternating difference is an integral with one sign. -/
theorem positive_transform_difference (μ : Measure Ω) (W Y : Ω → ℝ)
    (hw : Integrable W μ) (mY : Measurable Y) (nn : ∀ᵐ ω ∂μ, 0≤Y ω)
    {h : ℝ} (hh : 0<h) (n : ℕ) :
    reciprocalDiff h n (positiveTransform μ W Y) 0 / h^n =
      ∫ ω, W ω*((1-exp (-(h*Y ω)))/h)^n ∂μ := by
  have sample (u : ℝ) (hu : 0≤u) : Integrable (fun ω => W ω * exp (-(u*Y ω))) μ := by
    apply hw.norm.mono' (hw.aestronglyMeasurable.mul ((measurable_const.mul mY).neg.exp.aestronglyMeasurable))
    filter_upwards [nn] with ω hω
    change ‖W ω * exp (-(u*Y ω))‖ ≤ ‖W ω‖
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu hω)))
  have e := reciprocalDiff_integral μ (fun u ω => W ω*exp (-(u*Y ω))) hh.le sample n 0 le_rfl
  unfold positiveTransform
  rw [e.2,←integral_div]
  simp [diff_exp,div_pow,mul_div_assoc]

/-- Infinite nth weighted moment forces the alternating nth difference,
divided by the charge-squared step to power n, to tend to positive infinity. -/
theorem divergent_transform_difference (μ : Measure Ω) (W Y : Ω → ℝ)
    (hw : Integrable W μ) (mY : Measurable Y) (nw : ∀ᵐ ω ∂μ, 0≤W ω)
    (nn : ∀ᵐ ω ∂μ, 0≤Y ω) (n : ℕ) (bad : ¬ Integrable (fun ω => W ω * Y ω^n) μ) :
    Tendsto (fun h => reciprocalDiff h n (positiveTransform μ W Y) 0 / h^n)
      (𝓝[>] (0:ℝ)) atTop := by
  let Q (h : ℝ) (ω : Ω) := W ω*((1-exp (-(h*Y ω)))/h)^n
  have meas (h) : AEStronglyMeasurable (Q h) μ :=
    hw.aestronglyMeasurable.mul ((((measurable_const.sub (measurable_const.mul mY).neg.exp).div_const h).pow_const n).aestronglyMeasurable)
  have Qint {h} (hp : 0<h) : Integrable (Q h) μ := by
    apply (hw.norm.mul_const (h⁻¹^n)).mono' (meas h)
    filter_upwards [nn] with ω hω
    have ex := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.le hω))
    have q0 : 0 ≤ (1-exp (-(h*Y ω)))/h := div_nonneg (sub_nonneg.mpr ex) hp.le
    dsimp only [Q]
    rw [norm_mul,norm_pow,Real.norm_of_nonneg q0]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ q0
    rw [←one_div]; exact div_le_div_of_nonneg_right (by linarith [exp_pos (-(h*Y ω))]) hp.le
  have infiniteMoment : (∫⁻ ω, ENNReal.ofReal (W ω * Y ω^n) ∂μ) = ⊤ := by
    by_contra notTop
    exact bad ((lintegral_ofReal_ne_top_iff_integrable
      (hw.aestronglyMeasurable.mul (mY.pow_const n).aestronglyMeasurable)
      ((nw.and nn).mono fun _ h => mul_nonneg h.1 (pow_nonneg h.2 _))).mp notTop)
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro t ht
  have point (ω) : Tendsto (fun i => ENNReal.ofReal (Q (t i) ω)) atTop (𝓝 (ENNReal.ofReal (W ω * Y ω^n))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (((UV.NeutralTipCharge.scalar_spectral_limit (Y ω)).comp ht).pow n))
  have bound := lintegral_liminf_le' (μ:=μ) (fun i => (meas (t i)).aemeasurable.ennreal_ofReal)
  have fatou : ⊤ ≤ liminf (fun i => ∫⁻ ω, ENNReal.ofReal (Q (t i) ω) ∂μ) atTop := by
    rw [←infiniteMoment]
    exact (lintegral_congr (fun ω => (point ω).liminf_eq.symm)).le.trans bound
  apply (tendsto_of_le_liminf_of_limsup_le fatou le_top).congr'
  filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
  change 0<t i at hi
  rw [Function.comp_apply,positive_transform_difference μ W Y hw mY nn hi n]
  exact (ofReal_integral_eq_lintegral_ofReal (Qint hi) ((nw.and nn).mono fun ω h => mul_nonneg h.1
    (pow_nonneg (div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hi.le h.2)))) hi.le) n))).symm

end UV.ClosedReturn
