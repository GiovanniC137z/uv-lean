import UV.NonnegativeCompoundPoisson
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Finite truncations of the positive stable Levy measure. Their actual
compound-Poisson transforms converge to exp(-u^r), with normalization obtained
from the proved fractional Laplace integral rather than a Gamma identity. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
namespace UV

def stableLevyTruncation (r δ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi δ)).withDensity
    (fun τ : ℝ => ENNReal.ofReal (τ ^ (-r - 1) / fractionalLaplaceConstant r))

def stableLevyTruncationNN (r δ : ℝ) : Measure ℝ≥0 :=
  Measure.map Real.toNNReal (stableLevyTruncation r δ)

theorem stableLevyTruncation_finite {r δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hδ : 0 < δ) :
    IsFiniteMeasure (stableLevyTruncation r δ) := by
  have hC := fractionalLaplaceConstant_pos hr hr1
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -r - 1 < -1) hδ).div_const
    (fractionalLaplaceConstant r)
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact div_nonneg (rpow_nonneg (hδ.le.trans hτ.le) _) hC.le)]
  exact ENNReal.ofReal_ne_top

theorem stableLevyTruncationNN_finite {r δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hδ : 0 < δ) :
    IsFiniteMeasure (stableLevyTruncationNN r δ) := by
  letI := stableLevyTruncation_finite hr hr1 hδ
  exact inferInstanceAs (IsFiniteMeasure (Measure.map Real.toNNReal (stableLevyTruncation r δ)))

theorem stableLevyTruncation_deficit {r δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hδ : 0 < δ)
    (u : ℝ) :
    (∫ τ : ℝ≥0, 1 - exp (-(τ : ℝ) * u) ∂stableLevyTruncationNN r δ) =
      (∫ τ : ℝ in Ioi δ, (1 - exp (-u * τ)) * τ ^ (-r - 1)) /
        fractionalLaplaceConstant r := by
  have hC := fractionalLaplaceConstant_pos hr hr1
  rw [stableLevyTruncationNN, integral_map (by fun_prop) (by fun_prop),
    stableLevyTruncation, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)), ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro τ hτ
  dsimp only
  have hτ0 : 0 ≤ τ := hδ.le.trans hτ.le
  rw [ENNReal.toReal_ofReal (div_nonneg (rpow_nonneg hτ0 _) hC.le),
    Real.coe_toNNReal τ hτ0]
  simp only [smul_eq_mul]
  rw [show -τ * u = -u * τ by ring]
  ring

theorem stableLevyTruncation_laplace {r δ u : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hδ : 0 < δ) (hu : 0 ≤ u) :
    nnLaplace (nnCompoundPoisson (stableLevyTruncationNN r δ)) u =
      exp (-((∫ τ : ℝ in Ioi δ, (1 - exp (-u * τ)) * τ ^ (-r - 1)) /
        fractionalLaplaceConstant r)) := by
  letI := stableLevyTruncationNN_finite hr hr1 hδ
  rw [nnCompoundPoisson_laplace_deficit _ hu, stableLevyTruncation_deficit hr hr1 hδ u]

theorem stableLevyTruncation_deficit_tendsto {r u : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hu : 0 < u) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (∫ τ : ℝ in Ioi (δ n), (1 - exp (-u * τ)) * τ ^ (-r - 1)) /
      fractionalLaplaceConstant r) atTop (𝓝 (u ^ r)) := by
  have hc := (aecover_Ioi_of_Ioi (μ := volume) hδlim).integral_tendsto_of_countably_generated
    (fractionalLaplace_scaled_integrable hr hr1 hu)
  have he (n : ℕ) :
      (∫ τ : ℝ in Ioi (δ n), (1 - exp (-u * τ)) * τ ^ (-r - 1) ∂volume.restrict (Ioi 0)) =
      ∫ τ : ℝ in Ioi (δ n), (1 - exp (-u * τ)) * τ ^ (-r - 1) := by
    rw [Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (hδ n).le)]
  simp_rw [he] at hc
  have hh := hc.div_const (fractionalLaplaceConstant r)
  rw [fractionalLaplace_scaled_integral hr hr1 hu,
    mul_div_cancel_right₀ _ (fractionalLaplaceConstant_pos hr hr1).ne'] at hh
  exact hh

theorem stable_compound_laplace_tendsto {r u : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hu : 0 < u) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => nnLaplace (nnCompoundPoisson (stableLevyTruncationNN r (δ n))) u)
      atTop (𝓝 (exp (-(u ^ r)))) := by
  have h := (Real.continuous_exp.tendsto _).comp
    (stableLevyTruncation_deficit_tendsto hr hr1 hu hδ hδlim).neg
  apply h.congr'
  exact Eventually.of_forall (fun n => (stableLevyTruncation_laplace hr hr1 (hδ n) hu.le).symm)

end UV
