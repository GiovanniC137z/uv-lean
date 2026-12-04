import UV.CompletionNormalSpinGreen
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Charge continuity for the explicit Green kernel on the common radial Hilbert space. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.NormalSpin
namespace UV.Continuation.GreenContinuity

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

/-- Parameter continuity of the literal primitive, including the singular
endpoint in the integration interval. The uniform bound is one. -/
theorem primitive_charge_tendsto {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) :
    Tendsto (fun ν : ℝ => primitive ν r) (𝓝 μ) (𝓝 (primitive μ r)) := by
  simp only [primitive, intervalIntegral.integral_of_le hr]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
  · exact Eventually.of_forall fun ν => (weight_continuous ν).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds hμ] with ν hν
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) r) measurableSet_Ioc] with s hs
    rw [weight_of_positive hν hs.1, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by have hν0 : 0 < ν := hν; linarith) (by have hs0 := hs.1; positivity))
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) r) measurableSet_Ioc] with s hs
    have hc : Continuous (fun ν : ℝ => Real.exp (-2*ν/(3*s^3))) := by fun_prop
    rw [weight_of_positive hμ hs.1]
    apply hc.continuousAt.tendsto.congr'
    filter_upwards [Ioi_mem_nhds hμ] with ν hν
    exact (weight_of_positive hν hs.1).symm

/-- Pointwise parameter continuity of the actual two-solution Green kernel. -/
theorem kernel_charge_tendsto {μ : ℝ} (hμ : 0 < μ) (r s : ℝ) :
    Tendsto (fun ν : ℝ => kernel ν r s) (𝓝 μ) (𝓝 (kernel μ r s)) := by
  by_cases h : r ∈ Ioc (0 : ℝ) 1 ∧ s ∈ Ioc (0 : ℝ) 1
  · simp only [kernel, if_pos h, green, leftSolution, rightSolution, normalization]
    have hmin : 0 ≤ min r s := le_min h.1.1.le h.2.1.le
    have hmax : 0 ≤ max r s := h.1.1.le.trans (le_max_left _ _)
    have hg (x : ℝ) : Continuous (fun ν : ℝ => growth ν x) := by
      unfold growth
      fun_prop
    have hI := primitive_charge_tendsto hμ (r := 1) zero_le_one
    exact (((hg (min r s)).continuousAt.tendsto.mul
      (primitive_charge_tendsto hμ hmin)).mul
      ((hg (max r s)).continuousAt.tendsto.mul
        (hI.sub (primitive_charge_tendsto hμ hmax)))).div hI
      (normalization_positive hμ).ne'
  · simp only [kernel, if_neg h]
    exact tendsto_const_nhds

/-- A symmetric difference kernel has an absolute uniform bound two. -/
def differenceKernel {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    UV.WeightedRadialKernel.BoundedKernel where
  value := fun r s => kernel ν r s - kernel μ r s
  measurable := (kernel_measurable ν).sub (kernel_measurable μ)
  symmetric := fun r s => by rw [kernel_symmetric ν r s, kernel_symmetric μ r s]
  bound := 2
  bound_nonneg := by norm_num
  norm_le := fun r s => (norm_sub_le _ _).trans (by linarith [kernel_bound hν r s, kernel_bound hμ r s])

/-- L² row-square convergence with a charge-independent integrable bound. -/
theorem row_square_tendsto {μ : ℝ} (hμ : 0 < μ) (r : ℝ) :
    Tendsto (fun ν : ℝ => ∫ s, (kernel ν r s - kernel μ r s)^2 ∂radialMeasure)
      (𝓝 μ) (𝓝 0) := by
  have h : Tendsto (fun ν : ℝ => ∫ s, (kernel ν r s - kernel μ r s)^2 ∂radialMeasure)
      (𝓝 μ) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂radialMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (4 : ℝ))
    · exact Eventually.of_forall fun ν =>
        ((((kernel_measurable ν).comp (measurable_const.prodMk measurable_id)).sub
          ((kernel_measurable μ).comp (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds hμ] with ν hν
      exact Eventually.of_forall fun s => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (by simpa only [differenceKernel, Real.norm_eq_abs] using (differenceKernel hν hμ).norm_le r s) 2).trans_eq (by norm_num)
    · exact integrable_const _
    · exact Eventually.of_forall fun s => by
        simpa using ((kernel_charge_tendsto hμ r s).sub (tendsto_const_nhds (x := kernel μ r s))).pow 2
  simpa only [integral_zero] using h

/-- The kernel-square integrand is jointly measurable, including the cut-off
extension at the endpoints. This is the outer DCT's measurability premise. -/
theorem row_square_measurable (ν μ : ℝ) :
    Measurable (fun r : ℝ => ∫ s, (kernel ν r s - kernel μ r s)^2 ∂radialMeasure) := by
  exact (((kernel_measurable ν).sub (kernel_measurable μ)).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

/-- The exact integrated squared kernel difference tends to zero. -/
theorem kernel_square_tendsto {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun ν : ℝ => ∫ r, ∫ s, (kernel ν r s - kernel μ r s)^2 ∂radialMeasure ∂radialMeasure)
      (𝓝 μ) (𝓝 0) := by
  have h : Tendsto (fun ν : ℝ => ∫ r, ∫ s, (kernel ν r s - kernel μ r s)^2 ∂radialMeasure ∂radialMeasure)
      (𝓝 μ) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂radialMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (4 : ℝ))
    · exact Eventually.of_forall fun ν => (row_square_measurable ν μ).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds hμ] with ν hν
      exact Eventually.of_forall fun r => by
        have hmeas : AEStronglyMeasurable (fun s => (kernel ν r s-kernel μ r s)^2) radialMeasure :=
          ((((kernel_measurable ν).sub (kernel_measurable μ)).comp
            (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
        have hb : ∀ s, ‖(kernel ν r s-kernel μ r s)^2‖ ≤ 4 := fun s => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (by simpa only [differenceKernel, Real.norm_eq_abs] using (differenceKernel hν hμ).norm_le r s) 2).trans_eq (by norm_num)
        have hi : Integrable (fun s => (kernel ν r s-kernel μ r s)^2) radialMeasure :=
          (integrable_const (4 : ℝ)).mono' hmeas (Eventually.of_forall hb)
        have hle := integral_mono_ae hi (integrable_const (4 : ℝ))
          (Eventually.of_forall fun s => by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hb s)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        simpa [radialMeasure] using hle
    · exact integrable_const _
    · exact Eventually.of_forall fun r => row_square_tendsto hμ r
  simpa only [integral_zero] using h

/-- Square norm of the actual difference row. -/
theorem difference_row_norm_sq {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (r : ℝ) :
    ‖UV.WeightedRadialKernel.row (differenceKernel hν hμ) r‖^2 =
      ∫ s, (kernel ν r s-kernel μ r s)^2 ∂radialMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [UV.WeightedRadialKernel.row_coe (differenceKernel hν hμ) r] with s hs
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact congrArg (fun x : ℝ => x ^ 2) hs

/-- Pointwise row inner product of the actual difference of Green operators. -/
theorem difference_response {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure,
      ((greenOperator hν-greenOperator hμ) f) r =
        ⟪UV.WeightedRadialKernel.row (differenceKernel hν hμ) r, f⟫_ℝ := by
  have hi (α : ℝ) (hα : 0 < α) (r : ℝ) :
      Integrable (fun s => kernel α r s * f s) radialMeasure := by
    apply ((Lp.memLp f).integrable (by norm_num)).norm.mono'
    · exact (((kernel_measurable α).comp (measurable_const.prodMk measurable_id)).mul
        (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun s => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (kernel_bound hα r s)
  change ∀ᵐ r ∂radialMeasure,
    (greenOperator hν f-greenOperator hμ f) r = _
  filter_upwards [Lp.coeFn_sub (greenOperator hν f) (greenOperator hμ f),
    greenOperator_coe hν f, greenOperator_coe hμ f] with r hd h₁ h₂
  rw [hd, Pi.sub_apply, h₁, h₂, UV.WeightedRadialKernel.row_pair,
    ← integral_sub (hi ν hν r) (hi μ hμ r)]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by simp only [differenceKernel, sub_mul]

/-- Hilbert-Schmidt control of the actual Green operator difference. -/
theorem green_difference_norm_le {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) :
    ‖greenOperator hν-greenOperator hμ‖ ≤
      Real.sqrt (∫ r, ∫ s, (kernel ν r s-kernel μ r s)^2 ∂radialMeasure ∂radialMeasure) := by
  let Q := fun r : ℝ => ∫ s, (kernel ν r s-kernel μ r s)^2 ∂radialMeasure
  have hQ (r : ℝ) : Q r = ‖UV.WeightedRadialKernel.row (differenceKernel hν hμ) r‖^2 :=
    (difference_row_norm_sq hν hμ r).symm
  have hN (r : ℝ) : 0 ≤ Q r := by rw [hQ]; positivity
  have hB (r : ℝ) : ‖Q r‖ ≤ 4 := by
    rw [Real.norm_of_nonneg (hN r), hQ]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (UV.WeightedRadialKernel.row_bound (differenceKernel hν hμ) r) 2).trans_eq (by norm_num [differenceKernel])
  have hI : Integrable Q radialMeasure := (integrable_const (4 : ℝ)).mono'
    (row_square_measurable ν μ).aestronglyMeasurable (Eventually.of_forall hB)
  have hIn : 0 ≤ ∫ r, Q r ∂radialMeasure := integral_nonneg hN
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hIn, ← integral_mul_const]
  let v := (greenOperator hν-greenOperator hμ) f
  change ‖v‖^2 ≤ _
  have hv : ‖v‖^2 = ∫ r, ‖v r‖^2 ∂radialMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hv]
  apply integral_mono_ae ((Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)) (hI.mul_const _)
  filter_upwards [difference_response hν hμ f] with r hr
  change ‖v r‖^2 ≤ Q r * ‖f‖^2
  rw [show v r = _ from hr, hQ, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

end UV.Continuation.GreenContinuity

run_cmd do
  if ← Lean.MonadLog.hasErrors then throwError "Green continuity source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.Continuation.GreenContinuity.primitive_charge_tendsto,
    `UV.Continuation.GreenContinuity.kernel_charge_tendsto,
    `UV.Continuation.GreenContinuity.row_square_tendsto,
    `UV.Continuation.GreenContinuity.row_square_measurable,
    `UV.Continuation.GreenContinuity.kernel_square_tendsto,
    `UV.Continuation.GreenContinuity.difference_row_norm_sq,
    `UV.Continuation.GreenContinuity.difference_response,
    `UV.Continuation.GreenContinuity.green_difference_norm_le]
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Green continuity axiom {dependency}"
  Lean.logInfo m!"Green continuity roots audited: {roots.size}"
