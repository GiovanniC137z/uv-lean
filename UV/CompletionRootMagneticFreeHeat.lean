import UV.CompletionRootMagneticFreeGraph
import UV.CompletionRootMagneticHeatGenerator

/-! The actual zero-field heat semigroup of the literal four-dimensional
free differential closure. Its full generator graph is derived by the
same physical Fourier unitary and maximal multiplier argument as for
the magnetic operator.
-/

noncomputable section
open scoped NNReal
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
open UV.RootMagneticPhysicalFourier UV.RootMagneticInverseFourier
open UV.RootMagneticHeatSemigroup UV.RootMagneticHeatGenerator
open UV.RootMagneticFreeGraph

namespace UV.RootMagneticFreeHeat

def freeHeat (v : ℝ) (t : ℝ≥0) : FreeCarrier →L[ℂ] FreeCarrier :=
  (physicalFourier (V := FourSpace)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((spectralHeat (physicalMomentumMeasure FourSpace) (freeEnergy v)
      (freeEnergy_measurable v) (freeEnergy_nonneg v) t).comp
        (physicalFourier (V := FourSpace)).toLinearIsometry.toContinuousLinearMap)

theorem freeHeat_coefficients (v : ℝ) (t : ℝ≥0) (f : FreeCarrier) :
    ⇑(physicalFourier (freeHeat v t f)) =ᵐ[physicalMomentumMeasure FourSpace]
      fun k => (Real.exp (-(t : ℝ) * freeEnergy v k) : ℂ) * physicalFourier f k := by
  change ⇑(physicalFourier (physicalFourier.symm
    (spectralHeat (physicalMomentumMeasure FourSpace) (freeEnergy v)
      (freeEnergy_measurable v) (freeEnergy_nonneg v) t (physicalFourier f)))) =ᵐ[_] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact spectralHeat_ae _ _ _ _ _ _

theorem freeHeat_zero (v : ℝ) : freeHeat v 0 = ContinuousLinearMap.id ℂ FreeCarrier := by
  ext f
  simp [freeHeat, spectralHeat_zero]

theorem freeHeat_add (v : ℝ) (s t : ℝ≥0) :
    freeHeat v (s + t) = (freeHeat v s).comp (freeHeat v t) := by
  ext f
  simp [freeHeat, spectralHeat_add]

theorem freeHeat_contraction (v : ℝ) (t : ℝ≥0) (f : FreeCarrier) :
    ‖freeHeat v t f‖ ≤ ‖f‖ := by
  change ‖physicalFourier.symm
    (spectralHeat (physicalMomentumMeasure FourSpace) (freeEnergy v)
      (freeEnergy_measurable v) (freeEnergy_nonneg v) t (physicalFourier f))‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map, ← (physicalFourier (V := FourSpace)).norm_map f]
  exact spectralHeat_contraction _ _ _ _ _ _

theorem freeHeat_strongly_continuous (v : ℝ) (f : FreeCarrier) :
    Continuous (fun t : ℝ≥0 => freeHeat v t f) :=
  (physicalFourier (V := FourSpace)).symm.continuous.comp
    (spectralHeat_strongly_continuous (physicalMomentumMeasure FourSpace) (freeEnergy v)
      (freeEnergy_measurable v) (freeEnergy_nonneg v) (physicalFourier f))

theorem freeHeat_adjoint (v : ℝ) (t : ℝ≥0) : (freeHeat v t).adjoint = freeHeat v t := by
  let U := physicalFourier (V := FourSpace)
  let A := spectralHeat (physicalMomentumMeasure FourSpace) (freeEnergy v)
    (freeEnergy_measurable v) (freeEnergy_nonneg v) t
  have hA : A = A.adjoint := (spectralHeat_adjoint _ _ _ _ _).symm
  have hsym := (ContinuousLinearMap.eq_adjoint_iff A A).mp hA
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  calc
    ⟪freeHeat v t f, g⟫_ℂ = ⟪U (freeHeat v t f), U g⟫_ℂ := (U.inner_map_map _ _).symm
    _ = ⟪A (U f), U g⟫_ℂ := by
      change ⟪U (U.symm (A (U f))), U g⟫_ℂ = _
      rw [U.apply_symm_apply]
    _ = ⟪U f, A (U g)⟫_ℂ := hsym _ _
    _ = ⟪U f, U (freeHeat v t g)⟫_ℂ := by
      change _ = ⟪U f, U (U.symm (A (U g)))⟫_ℂ
      rw [U.apply_symm_apply]
    _ = ⟪f, freeHeat v t g⟫_ℂ := U.inner_map_map _ _

theorem freeHeat_generator_iff (v : ℝ) (f g : FreeCarrier) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (freeHeat v (positiveTime t) f - f))
      (𝓝[>] 0) (𝓝 (-g)) ↔ (f, g) ∈ (freeOperator v).graph := by
  let U := physicalFourier (V := FourSpace)
  have hmap (t : ℝ) :
      U ((t : ℂ)⁻¹ • (freeHeat v (positiveTime t) f - f)) =
        (t : ℂ)⁻¹ • (spectralHeat (physicalMomentumMeasure FourSpace) (freeEnergy v)
          (freeEnergy_measurable v) (freeEnergy_nonneg v) (positiveTime t) (U f) - U f) := by
    simp only [U, map_smul, map_sub, freeHeat, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply]
  constructor
  · intro h
    have hU := (U.continuous.tendsto (-g)).comp h
    simp only [Function.comp_def, hmap, map_neg] at hU
    have hp := (spectralHeat_generator_iff (physicalMomentumMeasure FourSpace) (freeEnergy v)
      (freeEnergy_measurable v) (freeEnergy_nonneg v) (U f) (U g)).mp hU
    exact (UV.sourceUnitaryConjugate_graph_mem_iff U _ (f, g)).mpr hp
  · intro hp
    have hSpec := (spectralHeat_generator_iff (physicalMomentumMeasure FourSpace) (freeEnergy v)
      (freeEnergy_measurable v) (freeEnergy_nonneg v) (U f) (U g)).mpr
        ((UV.sourceUnitaryConjugate_graph_mem_iff U _ (f, g)).mp hp)
    have h := (U.symm.continuous.tendsto (-U g)).comp hSpec
    have he (t : ℝ) : U.symm ((t : ℂ)⁻¹ •
        (spectralHeat (physicalMomentumMeasure FourSpace) (freeEnergy v)
          (freeEnergy_measurable v) (freeEnergy_nonneg v) (positiveTime t) (U f) - U f)) =
          (t : ℂ)⁻¹ • (freeHeat v (positiveTime t) f - f) := by
      rw [← hmap, U.symm_apply_apply]
    simpa only [Function.comp_def, he, map_neg, U.symm_apply_apply] using h

theorem free_heat_generator_literal_graph (v : ℝ) :
    {p : FreeCarrier × FreeCarrier |
      Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (freeHeat v (positiveTime t) p.1 - p.1))
        (𝓝[>] 0) (𝓝 (-p.2))} = (freeLiteralGraph v).topologicalClosure := by
  rw [freeLiteralGraph_closure]
  ext p
  exact freeHeat_generator_iff v p.1 p.2

def freeHeatAmplitude (v τ : ℝ) (f : FreeAmplitude) : FreeAmplitude := by
  let g : FourSpace → ℂ := fun k => (Real.exp (-τ * freeEnergy v k) : ℂ) * f.val k
  have hE : ContDiff ℝ ∞ (freeEnergy v) := (contDiff_norm_sq ℝ).add contDiff_const
  have hg : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hE).exp).mul (f.val.smooth ⊤)
  have hs : HasCompactSupport g := f.property.mul_left
  exact ⟨hs.toSchwartzMap hg, hs⟩

theorem freeHeatAmplitude_apply (v τ : ℝ) (f : FreeAmplitude) (k : FourSpace) :
    (freeHeatAmplitude v τ f).val k =
      (Real.exp (-τ * freeEnergy v k) : ℂ) * f.val k := rfl

theorem freeHeat_core (v : ℝ) (τ : ℝ≥0) (f : FreeAmplitude) :
    freeHeat v τ (freeLiteralCoreVector f) = freeLiteralCoreVector (freeHeatAmplitude v τ f) := by
  have he : spectralHeat (physicalMomentumMeasure FourSpace) (freeEnergy v)
      (freeEnergy_measurable v) (freeEnergy_nonneg v) τ (freeAmplitudeToLp f) =
        freeAmplitudeToLp (freeHeatAmplitude v τ f) := by
    apply Lp.ext
    filter_upwards [spectralHeat_ae (physicalMomentumMeasure FourSpace) (freeEnergy v)
      (freeEnergy_measurable v) (freeEnergy_nonneg v) τ (freeAmplitudeToLp f),
      f.val.coeFn_toLp 2 (physicalMomentumMeasure FourSpace),
      (freeHeatAmplitude v τ f).val.coeFn_toLp 2 (physicalMomentumMeasure FourSpace)] with k hh hf hg
    rw [hh]
    unfold freeAmplitudeToLp
    rw [hf, hg, freeHeatAmplitude_apply]
  simp only [freeLiteralCoreVector, inverseCompactSchwartz_toLp]
  change physicalFourier.symm
    (spectralHeat (physicalMomentumMeasure FourSpace) (freeEnergy v)
      (freeEnergy_measurable v) (freeEnergy_nonneg v) τ
        (physicalFourier (physicalFourier.symm (freeAmplitudeToLp f)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, he]
  rfl

theorem freeLiteralCoreVector_dense : DenseRange freeLiteralCoreVector := by
  have he : freeLiteralCoreVector =
      (physicalFourier (V := FourSpace)).symm ∘ freeAmplitudeToLp := by
    funext f
    exact inverseCompactSchwartz_toLp f.val f.property
  rw [he]
  exact (physicalFourier (V := FourSpace)).symm.surjective.denseRange.comp
    freeAmplitudeToLp_dense (physicalFourier (V := FourSpace)).symm.continuous

end UV.RootMagneticFreeHeat

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the actual free heat-semigroup audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticFreeHeat.freeHeat_coefficients,
    `UV.RootMagneticFreeHeat.freeHeat_zero,
    `UV.RootMagneticFreeHeat.freeHeat_add,
    `UV.RootMagneticFreeHeat.freeHeat_contraction,
    `UV.RootMagneticFreeHeat.freeHeat_strongly_continuous,
    `UV.RootMagneticFreeHeat.freeHeat_adjoint,
    `UV.RootMagneticFreeHeat.freeHeat_generator_iff,
    `UV.RootMagneticFreeHeat.free_heat_generator_literal_graph,
    `UV.RootMagneticFreeHeat.freeHeatAmplitude_apply,
    `UV.RootMagneticFreeHeat.freeHeat_core,
    `UV.RootMagneticFreeHeat.freeLiteralCoreVector_dense
  ]
  for name in roots do
    unless env.contains name do throwError "Missing actual free heat-semigroup theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticFreeHeat).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticFreeHeat"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved actual free heat-semigroup axiom {name}"
  Lean.logInfo m!"Actual free heat-semigroup public roots: {roots.size}"
  Lean.logInfo m!"Actual free heat-semigroup compiled declarations: {names.length}"
  Lean.logInfo m!"Actual free heat-semigroup transitive axioms: {state.axioms.toList}"
