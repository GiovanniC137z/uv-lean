import UV.ZeroCollarAngular
import UV.ContinueNormalHolonomyTheta

/-! Absolute summability of the shifted integer Gaussian, including displacements outside the fundamental interval, and a convenient transfer of Gaussian bounds. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ContinueNormalHolonomy
open private normalGauss_int_summable from UV.ContinueNormalHolonomyTheta

theorem gaussian_shift {v : ℝ} (hv : 0<v) (a : ℝ) :
    Summable (fun j : ℤ => exp (-v*((j:ℝ)-a)^2)) := by
  refine Summable.of_nonneg_of_le (fun _ => exp_nonneg _) ?_
    ((normalGauss_int_summable (half_pos hv)).mul_left (exp (v*a^2)))
  intro j
  rw [←exp_add,exp_le_exp]
  linarith only [mul_nonneg hv.le (sq_nonneg ((j:ℝ)-2*a))]

theorem sample_summable {F : ℝ → ℝ} {v C : ℝ} (hv : 0<v)
    (h : ∀ x,0≤x → 0≤F x ∧ F x≤C*exp (-v*x)) (a : ℝ) :
    Summable (sample F a) :=
  Summable.of_nonneg_of_le (fun _ => (h _ (sq_nonneg _)).1)
    (fun _ => (h _ (sq_nonneg _)).2) ((gaussian_shift hv a).mul_left C)

theorem sampled_scale {F : ℝ → ℝ} (d a : ℝ) :
    loss (fun x => d*F x) a=d*loss F a := by
  simp only [loss,angular,sample,tsum_mul_left,mul_sub]

end UV.QuarticTrace