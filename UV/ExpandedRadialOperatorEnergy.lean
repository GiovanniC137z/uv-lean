import UV.ExpandedRadialOperatorPositive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
Identification of the constructed operator's quadratic form on smooth
compactly supported tests with the actual singular Dirichlet energy.
This is an equality of integrals and Hilbert-space inner products, not
an assumed correspondence between an abstract form and the differential
expression.  The closure and form-core identification remain separate.
-/

noncomputable section

open Set MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped ContDiff InnerProductSpace

namespace UV.ExpandedRadialOperator

def radialEnergy (c : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ r, deriv u r ^ 2 + potential (3*c) r * u r ^ 2 ∂radialMeasure

theorem potential_test_continuous (c : ℝ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    Continuous (fun r => potential (3*c) r * u r) := by
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have h := (testExpression_continuous c u hu hsupp).add
    (hu'.continuous_deriv (by simp))
  convert h using 1
  funext r
  simp [dirichletExpression]

theorem test_energy_integrable (c : ℝ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    Integrable (fun r => deriv u r ^ 2 + potential (3*c) r * u r ^ 2) radialMeasure := by
  have hV := (potential_test_continuous c u hu hsupp).mul hu.continuous
  have hC := (hu.continuous_deriv (by simp)).pow 2 |>.add hV
  have h : Integrable (fun r => deriv u r ^ 2 + potential (3*c) r * u r * u r)
      radialMeasure := hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  convert h using 1
  funext r
  ring

theorem test_integrationByParts (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hsupp : tsupport u ⊆ Ioo 0 1) :
    (∫ r, u r * deriv (deriv u) r ∂radialMeasure) =
      -(∫ r, deriv u r ^ 2 ∂radialMeasure) := by
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1) (u := u) (v := deriv u)
    (u' := deriv u) (v' := deriv (deriv u))
    (fun _ _ => (hu.differentiable (by simp)).differentiableAt.hasDerivAt)
    (fun _ _ => (hu'.differentiable (by simp)).differentiableAt.hasDerivAt)
    (hu'.continuous.intervalIntegrable 0 1)
    ((hu'.continuous_deriv (by simp)).intervalIntegrable 0 1)
  have h0 : u 0 = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => lt_irrefl 0 (hsupp h).1)
  have h1 : u 1 = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => lt_irrefl 1 (hsupp h).2)
  simpa [h0, h1, pow_two, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    radialMeasure] using h

/-- The quadratic form of the actual operator agrees exactly with the
singular Dirichlet energy on every smooth supported test. -/
theorem radialOperator_test_energy {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    ⟪radialOperator hc ⟨regularRadial u hu.continuous,
      radialOperator_test_mem hc u hu hsupp⟩, regularRadial u hu.continuous⟫_ℝ =
      radialEnergy c u := by
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have hV : Integrable (fun r => potential (3*c) r * u r ^ 2) radialMeasure := by
    have h : Integrable (fun r => potential (3*c) r * u r * u r) radialMeasure :=
      ((potential_test_continuous c u hu hsupp).mul hu.continuous).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    convert h using 1
    funext r
    ring
  have hD : Integrable (fun r => deriv u r ^ 2) radialMeasure :=
    (hu'.continuous.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hU : Integrable (fun r => u r * deriv (deriv u) r) radialMeasure :=
    (hu.continuous.mul (hu'.continuous_deriv (by simp))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [radialOperator_on_test hc u hu hsupp, L2.inner_def]
  calc
    _ = ∫ r, dirichletExpression c u r * u r ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [regularRadial_coe (dirichletExpression c u)
        (testExpression_continuous c u hu hsupp), regularRadial_coe u hu.continuous]
        with r hr hs
      simp [hr, hs, mul_comm]
    _ = (∫ r, potential (3*c) r * u r ^ 2 ∂radialMeasure) -
        (∫ r, u r * deriv (deriv u) r ∂radialMeasure) := by
      rw [← integral_sub hV hU]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun r => by dsimp [dirichletExpression]; ring)
    _ = radialEnergy c u := by
      rw [test_integrationByParts u hu hsupp, radialEnergy, integral_add hD hV]
      ring

end UV.ExpandedRadialOperator
