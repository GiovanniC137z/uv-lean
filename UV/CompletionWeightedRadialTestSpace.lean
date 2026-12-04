import UV.CompletionWeightedRadialGreen
import UV.ExpandedRadialOperatorTestSpace
import Lean.Util.CollectAxioms

/-! The actual weighted radial test space in ordinary L2.

Multiplication by sqrt(f) embeds the original weighted smooth tests.
The range is dense even though f vanishes at the tip: orthogonality
implies that sqrt(f) times the candidate orthogonal vector vanishes
as a distribution on the open interval, where f is strictly positive.
No lower bound for f at zero, or density premise, is assumed.
-/

noncomputable section
open MeasureTheory Set Real
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.ExpandedRadialOperator (radialTests)
open scoped ContDiff InnerProductSpace

namespace UV.WeightedRadial
scoped instance : CoeFun (↥radialTests) (fun _ => ℝ → ℝ) := ⟨Subtype.val⟩

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

def weightedTestEmbedding (f : ℝ → ℝ) (hf : Continuous f) :
    radialTests →ₗ[ℝ] RealRadialL2 where
  toFun u := regularRadial (fun r => sqrt (f r) * u r)
    ((Real.continuous_sqrt.comp hf).mul u.property.1.continuous)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [regularRadial_coe (fun r => sqrt (f r) * (u + v) r)
        ((Real.continuous_sqrt.comp hf).mul (u + v).property.1.continuous),
      regularRadial_coe (fun r => sqrt (f r) * u r)
        ((Real.continuous_sqrt.comp hf).mul u.property.1.continuous),
      regularRadial_coe (fun r => sqrt (f r) * v r)
        ((Real.continuous_sqrt.comp hf).mul v.property.1.continuous),
      Lp.coeFn_add
        (regularRadial (fun r => sqrt (f r) * u r)
          ((Real.continuous_sqrt.comp hf).mul u.property.1.continuous))
        (regularRadial (fun r => sqrt (f r) * v r)
          ((Real.continuous_sqrt.comp hf).mul v.property.1.continuous))]
      with r hr hu hv ha
    rw [hr, ha, Pi.add_apply, hu, hv]
    change sqrt (f r) * (u r + v r) = _
    ring
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [regularRadial_coe (fun r => sqrt (f r) * (a • u) r)
        ((Real.continuous_sqrt.comp hf).mul (a • u).property.1.continuous),
      regularRadial_coe (fun r => sqrt (f r) * u r)
        ((Real.continuous_sqrt.comp hf).mul u.property.1.continuous),
      Lp.coeFn_smul a
        (regularRadial (fun r => sqrt (f r) * u r)
          ((Real.continuous_sqrt.comp hf).mul u.property.1.continuous))]
      with r hr hu hs
    rw [RingHom.id_apply, hr, hs, Pi.smul_apply, hu, smul_eq_mul]
    change sqrt (f r) * (a * u r) = _
    ring

theorem weightedTestEmbedding_coe (f : ℝ → ℝ) (hf : Continuous f) (u : radialTests) :
    ∀ᵐ r ∂radialMeasure, weightedTestEmbedding f hf u r = sqrt (f r) * u r :=
  regularRadial_coe _ ((Real.continuous_sqrt.comp hf).mul u.property.1.continuous)

theorem weightedTestEmbedding_norm_sq (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < f r) (u : radialTests) :
    ‖weightedTestEmbedding f hf u‖ ^ 2 =
      ∫ r, f r * (u r) ^ 2 ∂radialMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightedTestEmbedding_coe f hf u,
    ae_restrict_mem measurableSet_Ioc] with r hr hs
  simp only [hr, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (hpos r hs).le]

theorem weightedRadial_product_integrable (f : ℝ → ℝ) (hf : Continuous f)
    (u : RealRadialL2) :
    Integrable (fun r => sqrt (f r) * u r) radialMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (Real.continuous_sqrt.comp hf).continuousOn
  apply (((Lp.memLp u).integrable (by norm_num)).norm.const_mul C).mono'
  · exact ((Real.continuous_sqrt.comp hf).measurable.mul
      (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC r ⟨hr.1.le, hr.2⟩) (norm_nonneg _)

theorem weightedTestRange_orthogonal_eq_bot (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) :
    (LinearMap.range (weightedTestEmbedding f hf))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro u hu
  change u = 0
  have hL1 := weightedRadial_product_integrable f hf u
  have htest :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hL1.locallyIntegrable.locallyIntegrableOn _)
      (fun ψ hψ _ hs => by
        let t : radialTests := ⟨ψ, hψ, hs⟩
        have h := hu (weightedTestEmbedding f hf t) ⟨t, rfl⟩
        rw [L2.inner_def] at h
        refine (integral_congr_ae ?_).trans h
        filter_upwards [weightedTestEmbedding_coe f hf t] with r hr
        simp [hr, t, mul_comm, mul_assoc])
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  apply Lp.ext
  filter_upwards [htest, hmem, Lp.coeFn_zero ℝ 2 radialMeasure] with r hr hs hz
  have hzero : u r = 0 := (mul_eq_zero.mp (hr hs)).resolve_left
    (Real.sqrt_pos.mpr (hpos r hs)).ne'
  exact hzero.trans hz.symm

theorem weightedTestRange_dense (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) :
    Dense (Set.range (weightedTestEmbedding f hf)) := by
  change Dense ((LinearMap.range (weightedTestEmbedding f hf)) : Set RealRadialL2)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    weightedTestRange_orthogonal_eq_bot f hf hpos, Submodule.bot_orthogonal_eq_top]

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial test-space audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.weightedTestEmbedding_coe,
    `UV.WeightedRadial.weightedTestEmbedding_norm_sq,
    `UV.WeightedRadial.weightedRadial_product_integrable,
    `UV.WeightedRadial.weightedTestRange_orthogonal_eq_bot,
    `UV.WeightedRadial.weightedTestRange_dense]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial test-space root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial test-space axiom {dependency}"
  Lean.logInfo m!"Weighted radial test-space roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial test-space namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial test-space transitive axioms: {state.axioms.toList}"
