import UV.KernelRayRefinements
import UV.HeatMeasure
import UV.GeneralQED

/-! The actual interpolation law, its zero atom, and its differentiated
kernel factors. The final theorems retain the undamped QED tensor. -/

noncomputable section
open MeasureTheory Set Real Filter Metric
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace UV

def affineKernelInterpolation (F : ℝ → ℝ) (t u : ℝ) : ℝ := (1 - t) + t * F u

def affineKernelMeasure (ρ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - t) • Measure.dirac 0 + ENNReal.ofReal t • ρ

theorem affineKernelMeasure_atom (ρ : Measure ℝ) (hρ : ρ {0} = 0) (t : ℝ) :
    affineKernelMeasure ρ t {0} = ENNReal.ofReal (1 - t) := by
  simp [affineKernelMeasure, Measure.add_apply, Measure.smul_apply, hρ]

theorem affineKernelMeasure_atom_positive (ρ : Measure ℝ) (hρ : ρ {0} = 0)
    {t : ℝ} (ht : t < 1) : 0 < affineKernelMeasure ρ t {0} := by
  rw [affineKernelMeasure_atom ρ hρ]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)

theorem affineKernelMeasure_probability (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (affineKernelMeasure ρ t) := by
  constructor
  simp only [affineKernelMeasure, Measure.add_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [ht.2]) ht.1]
  norm_num

theorem affineKernelMeasure_laplace (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {u : ℝ} (hu : 0 ≤ u) :
    laplace (affineKernelMeasure ρ t) u = affineKernelInterpolation (laplace ρ) t u := by
  have hρ := nonnegative_laplace_integrable ρ hp hu
  have hδ : Integrable (fun τ : ℝ => Real.exp (-τ * u)) (Measure.dirac 0) :=
    integrable_dirac (by simp)
  unfold laplace affineKernelMeasure affineKernelInterpolation
  rw [integral_add_measure (hδ.smul_measure ENNReal.ofReal_ne_top)
    (hρ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure]
  simp [ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

theorem oqed_affineInterpolation_atom {a : ℝ} (ha : 0 < a) (M : ℝ) {t : ℝ}
    (ht : t < 1) :
    affineKernelMeasure (oqedHeatMeasure a M) t {0} = ENNReal.ofReal (1 - t) ∧
      0 < affineKernelMeasure (oqedHeatMeasure a M) t {0} :=
  ⟨affineKernelMeasure_atom _ (oqedHeatMeasure_no_atom_zero ha M) t,
    affineKernelMeasure_atom_positive _ (oqedHeatMeasure_no_atom_zero ha M) ht⟩

theorem affineKernelInterpolation_square_hasDerivAt (F : ℝ → ℝ) (u t : ℝ) :
    HasDerivAt (fun s : ℝ => affineKernelInterpolation F s u ^ 2)
      (2 * (F u - 1) * affineKernelInterpolation F t u) t := by
  have h : HasDerivAt (fun s : ℝ => ((1 - s) + s * F u) ^ 2)
      (2 * ((1 - t) + t * F u) * (-1 + F u)) t := by
    simpa using (((hasDerivAt_id t).const_sub 1).add
      ((hasDerivAt_id t).mul_const (F u))).pow 2
  convert h using 1
  dsimp [affineKernelInterpolation]
  ring

theorem affineKernelInterpolation_first_derivative (F : ℝ → ℝ) (u : ℝ) :
    deriv (fun t : ℝ => affineKernelInterpolation F t u ^ 2) 0 = 2 * (F u - 1) := by
  rw [(affineKernelInterpolation_square_hasDerivAt F u 0).deriv]
  simp [affineKernelInterpolation]

theorem affineKernelInterpolation_second_derivative (F : ℝ → ℝ) (u t : ℝ) :
    deriv (deriv (fun s : ℝ => affineKernelInterpolation F s u ^ 2)) t =
      2 * (F u - 1) ^ 2 := by
  have hd : deriv (fun s : ℝ => affineKernelInterpolation F s u ^ 2) =
      fun s => 2 * (F u - 1) * affineKernelInterpolation F s u := by
    funext s
    exact (affineKernelInterpolation_square_hasDerivAt F u s).deriv
  rw [hd]
  have h := (((hasDerivAt_id t).const_sub 1).add
    ((hasDerivAt_id t).mul_const (F u))).const_mul (2 * (F u - 1))
  convert h.deriv using 1
  simp only [one_mul]
  ring

theorem oqed_affineInterpolation_ultraviolet {a : ℝ} (ha : 0 < a) (M t : ℝ) :
    Tendsto (affineKernelInterpolation (kernel a M) t) atTop (𝓝 (1 - t)) := by
  have h := (kernel_tendsto_zero_invariant ha M).const_mul t
  simpa only [affineKernelInterpolation, mul_zero, add_zero] using h.const_add (1 - t)

theorem oqed_affineInterpolation_first_limit {a : ℝ} (ha : 0 < a) (M : ℝ) :
    Tendsto (fun u : ℝ => deriv (fun t : ℝ => affineKernelInterpolation (kernel a M) t u ^ 2) 0)
      atTop (𝓝 (-2)) := by
  simp_rw [affineKernelInterpolation_first_derivative]
  convert ((kernel_tendsto_zero_invariant ha M).sub_const 1).const_mul 2 using 1
  norm_num

theorem oqed_affineInterpolation_second_limit {a : ℝ} (ha : 0 < a) (M t : ℝ) :
    Tendsto (fun u : ℝ => deriv (deriv (fun s : ℝ =>
      affineKernelInterpolation (kernel a M) s u ^ 2)) t) atTop (𝓝 2) := by
  simp_rw [affineKernelInterpolation_second_derivative]
  convert (((kernel_tendsto_zero_invariant ha M).sub_const 1).pow 2).const_mul 2 using 1
  norm_num

theorem oqed_kernel_off_difference_limit {a : ℝ} (ha : 0 < a) (M : ℝ) :
    Tendsto (fun u : ℝ => kernel a M u ^ 2 - 1) atTop (𝓝 (-1)) := by
  simpa using ((kernel_tendsto_zero_invariant ha M).pow 2).sub_const 1

end UV
