import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Pass from a summable sequence of mean errors to pointwise convergence on a set of full measure. We use it twice, for a jointly measurable version of a current and for the full log weight. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open scoped ENNReal
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem summable_ae {f : ℕ → X → ℝ} (hp : ∀ n x,0≤f n x)
    (hi : ∀ n, Integrable (f n) μ) (hs : Summable fun n => ∫ x,f n x ∂μ) :
    ∀ᵐ x ∂μ,Summable (fun n => f n x) := by
  have hm (n) : AEMeasurable (fun x => ENNReal.ofReal (f n x)) μ :=
    (hi n).aemeasurable.ennreal_ofReal
  have ht : (∫⁻ x, ∑' n,ENNReal.ofReal (f n x) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (n) := ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hp n))
    simp_rw [←he]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hp n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) ht] with x hx
  exact (ENNReal.summable_toReal hx.ne).congr fun n => ENNReal.toReal_ofReal (hp n x)

theorem sum_errors {f : ℕ → X → ℝ} (hp : ∀ n x,0≤f n x)
    (hi : ∀ n, Integrable (f n) μ) (h : ∀ n,(∫ x,f n x ∂μ)≤(1/2:ℝ)^n) :
    ∀ᵐ x ∂μ,Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have hs := Summable.of_nonneg_of_le (fun n => integral_nonneg (hp n)) h
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
  exact (summable_ae hp hi hs).mono fun _ hx => hx.tendsto_atTop_zero

theorem close_sq {f : ℕ → X → ℝ} {g : X → ℝ}
    (hi : ∀ n, Integrable (fun x => (f n x-g x)^2) μ)
    (h : ∀ n,(∫ x,(f n x-g x)^2 ∂μ) ≤ (1/2:ℝ)^n) :
    ∀ᵐ x ∂μ,Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  filter_upwards [sum_errors (fun _ _ => sq_nonneg _) hi h] with x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.dist_eq] using hx.sqrt

theorem close_abs {f : ℕ → X → ℝ} {g : X → ℝ}
    (hi : ∀ n, Integrable (fun x => |f n x-g x|) μ)
    (h : ∀ n,(∫ x,|f n x-g x| ∂μ) ≤ (1/2:ℝ)^n) :
    ∀ᵐ x ∂μ,Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  filter_upwards [sum_errors (fun _ _ => abs_nonneg _) hi h] with x hx
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hx)

end UV.SlabPhoton.Vacuum
