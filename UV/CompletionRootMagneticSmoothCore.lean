import UV.CompletionRootMagneticGraphCoreCriterion

/-! A genuine Landau graph core consisting of finite sums of single
Hermite levels with smooth compactly supported momentum amplitudes.

The core density is proved by the imaginary resolvent: division by
`E+i` preserves these amplitudes, and the shifted core contains a dense
tensor family. Thus the graph-core assertion is derived, not supplied as
data. Its transport gives an actual spatial graph core; identifying the
literal smooth inverse-integral representative is the subsequent step.
-/

noncomputable section
open scoped SchwartzMap
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped InnerProductSpace ComplexConjugate ContDiff
open UV.RootMagneticPhysicalFourier UV.RootMagneticProductL2
open UV.RootMagneticLandauTransform UV.RootMagneticSpatialGraph
open UV.RootMagneticGraphCoreCriterion

namespace UV.RootMagneticSmoothCore

abbrev CompactAmplitude :=
  {f : 𝓢(Transverse, ℂ) // HasCompactSupport (f : Transverse → ℂ)}

def amplitudeToLp (f : CompactAmplitude) :
    Lp ℂ 2 (physicalMomentumMeasure Transverse) :=
  f.val.toLp 2 (physicalMomentumMeasure Transverse)

theorem amplitudeToLp_dense : DenseRange amplitudeToLp :=
  UV.RootMagneticL2Fourier.compact_schwartz_toL2_dense (physicalMomentumMeasure Transverse)

def modeVector (n : ℕ) (f : CompactAmplitude) : LandauCarrier :=
  pureTensor Measure.count (physicalMomentumMeasure Transverse) (countBasis n) (amplitudeToLp f)

theorem modeVector_ae (n : ℕ) (f : CompactAmplitude) :
    ⇑(modeVector n f) =ᵐ[spectralMeasure]
      fun z => if z.1 = n then f.val z.2 else 0 := by
  have hPull := (Measure.quasiMeasurePreserving_snd
    (μ := (Measure.count : Measure ℕ)) (ν := physicalMomentumMeasure Transverse)).ae_eq_comp
      (f.val.coeFn_toLp 2 (physicalMomentumMeasure Transverse))
  filter_upwards [pureTensor_ae Measure.count (physicalMomentumMeasure Transverse)
    (countBasis n) (amplitudeToLp f), hPull] with z hz hf
  change modeVector n f z = countBasis n z.1 * amplitudeToLp f z.2 at hz
  change amplitudeToLp f z.2 = f.val z.2 at hf
  rw [hz, hf, countBasis_apply]
  by_cases h : z.1 = n <;> simp [h]

def smoothSpectralCore : Submodule ℂ LandauCarrier :=
  Submodule.span ℂ (range (fun p : ℕ × CompactAmplitude => modeVector p.1 p.2))

theorem smoothSpectralCore_dense : Dense (smoothSpectralCore : Set LandauCarrier) :=
  basis_tensors_total_of_denseRange Measure.count (physicalMomentumMeasure Transverse)
    countBasis amplitudeToLp amplitudeToLp_dense

private theorem energy_smooth (b v : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun k : Transverse => (landauEnergy b v (n, k) : ℂ)) := by
  have h₁ : ContDiff ℝ ∞ (fun k : Transverse => k 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h₂ : ContDiff ℝ ∞ (fun k : Transverse => k 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact Complex.ofRealCLM.contDiff.comp ((((contDiff_const (c := UV.RootMagnetic.landauLevel |b| n)).add (h₁.pow 2)).add (h₂.pow 2)).add (contDiff_const (c := v ^ 2)))

def weightedAmplitude (b v : ℝ) (n : ℕ) (f : CompactAmplitude) : CompactAmplitude := by
  let g : Transverse → ℂ := fun k => (landauEnergy b v (n, k) : ℂ) * f.val k
  have hg : ContDiff ℝ ∞ g := (energy_smooth b v n).mul (f.val.smooth ⊤)
  have hs : HasCompactSupport g := f.property.mul_left
  exact ⟨hs.toSchwartzMap hg, hs⟩

theorem weightedAmplitude_apply (b v : ℝ) (n : ℕ) (f : CompactAmplitude) (k : Transverse) :
    (weightedAmplitude b v n f).val k = (landauEnergy b v (n, k) : ℂ) * f.val k := rfl

private theorem modeVector_weighted_ae (b v : ℝ) (n : ℕ) (f : CompactAmplitude) :
    (fun z => (landauEnergy b v z : ℂ) * modeVector n f z) =ᵐ[spectralMeasure]
      ⇑(modeVector n (weightedAmplitude b v n f)) := by
  filter_upwards [modeVector_ae n f, modeVector_ae n (weightedAmplitude b v n f)]
    with z hz hw
  rw [hz, hw]
  rcases z with ⟨m, k⟩
  by_cases h : m = n
  · subst m
    simp [weightedAmplitude_apply]
  · simp only [h, if_false, mul_zero]

theorem modeVector_mem_domain (b v : ℝ) (n : ℕ) (f : CompactAmplitude) :
    modeVector n f ∈ (realMultiplier spectralMeasure (landauEnergy b v)).domain := by
  exact (memLp_congr_ae (modeVector_weighted_ae b v n f)).mpr (Lp.memLp _)

theorem modeVector_image (b v : ℝ) (n : ℕ) (f : CompactAmplitude) :
    realMultiplier spectralMeasure (landauEnergy b v)
      ⟨modeVector n f, modeVector_mem_domain b v n f⟩ =
        modeVector n (weightedAmplitude b v n f) := by
  apply Lp.ext
  exact (UV.sourceL2Multiplier_coe _ _ _).trans (modeVector_weighted_ae b v n f)

theorem smoothSpectralCore_le_domain (b v : ℝ) :
    smoothSpectralCore ≤ (realMultiplier spectralMeasure (landauEnergy b v)).domain := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨n, f⟩, rfl⟩
  exact modeVector_mem_domain b v n f

def resolvedAmplitude (b v : ℝ) (n : ℕ) (f : CompactAmplitude) : CompactAmplitude := by
  let q : Transverse → ℂ := fun k => ((landauEnergy b v (n, k) : ℂ) + Complex.I)⁻¹
  have hne (k : Transverse) : (landauEnergy b v (n, k) : ℂ) + Complex.I ≠ 0 :=
    (UV.source_real_shift_bounds (landauEnergy b v (n, k)) Complex.I (by simp) (by simp)).1
  have hq : ContDiff ℝ ∞ q := ((energy_smooth b v n).add contDiff_const).inv hne
  let g : Transverse → ℂ := fun k => q k * f.val k
  have hg : ContDiff ℝ ∞ g := hq.mul (f.val.smooth ⊤)
  have hs : HasCompactSupport g := f.property.mul_left
  exact ⟨hs.toSchwartzMap hg, hs⟩

theorem resolvedAmplitude_apply (b v : ℝ) (n : ℕ) (f : CompactAmplitude) (k : Transverse) :
    (resolvedAmplitude b v n f).val k =
      ((landauEnergy b v (n, k) : ℂ) + Complex.I)⁻¹ * f.val k := rfl

theorem modeVector_resolvent (b v : ℝ) (n : ℕ) (f : CompactAmplitude) :
    realMultiplier spectralMeasure (landauEnergy b v)
      ⟨modeVector n (resolvedAmplitude b v n f),
        modeVector_mem_domain b v n (resolvedAmplitude b v n f)⟩ +
      Complex.I • modeVector n (resolvedAmplitude b v n f) = modeVector n f := by
  rw [modeVector_image]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add
      (modeVector n (weightedAmplitude b v n (resolvedAmplitude b v n f)))
      (Complex.I • modeVector n (resolvedAmplitude b v n f)),
    Lp.coeFn_smul Complex.I (modeVector n (resolvedAmplitude b v n f)),
    modeVector_ae n (weightedAmplitude b v n (resolvedAmplitude b v n f)),
    modeVector_ae n (resolvedAmplitude b v n f), modeVector_ae n f]
    with z ha hs hw hq hf
  rw [ha, Pi.add_apply, hs, hw, hf, Pi.smul_apply, hq]
  simp only [smul_eq_mul]
  rcases z with ⟨m, k⟩
  by_cases h : m = n
  · subst m
    simp only [if_true, weightedAmplitude_apply, resolvedAmplitude_apply]
    have hne := (UV.source_real_shift_bounds (landauEnergy b v (n, k)) Complex.I
      (by simp) (by simp)).1
    field_simp [hne]
  · simp only [h, if_false, mul_zero, add_zero]

theorem smoothSpectralCore_shift_dense (b v : ℝ) :
    DenseRange (shiftOnCore spectralMeasure (landauEnergy b v) smoothSpectralCore
      (smoothSpectralCore_le_domain b v)) := by
  let L := shiftOnCore spectralMeasure (landauEnergy b v) smoothSpectralCore
    (smoothSpectralCore_le_domain b v)
  have hcontain : smoothSpectralCore ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n, f⟩, rfl⟩
    let g := modeVector n (resolvedAmplitude b v n f)
    have hg : g ∈ smoothSpectralCore :=
      Submodule.subset_span ⟨(n, resolvedAmplitude b v n f), rfl⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    change realMultiplier spectralMeasure (landauEnergy b v)
      ⟨g, smoothSpectralCore_le_domain b v hg⟩ + Complex.I • g = modeVector n f
    exact modeVector_resolvent b v n f
  exact smoothSpectralCore_dense.mono hcontain

/-- Finite Landau levels with compact smooth momentum amplitudes form
an actual core of the full maximal spectral operator. -/
theorem smoothSpectralCore_hasCore (b v : ℝ) :
    (realMultiplier spectralMeasure (landauEnergy b v)).HasCore smoothSpectralCore :=
  realMultiplier_hasCore_of_dense_shift spectralMeasure (landauEnergy b v)
    (landauEnergy_measurable b v) smoothSpectralCore (smoothSpectralCore_le_domain b v)
    (smoothSpectralCore_shift_dense b v)

def smoothSpatialCore {b : ℝ} (hb : b ≠ 0) : Submodule ℂ SpatialCarrier :=
  smoothSpectralCore.comap (landauTransform hb).toLinearEquiv.toLinearMap

/-- This is the actual spatial graph core consisting of the inverse
Landau transforms of the displayed finite compact-smooth amplitudes. -/
theorem smoothSpatialCore_hasCore {b : ℝ} (hb : b ≠ 0) (v : ℝ) :
    (spatialSpectralOperator hb v).HasCore (smoothSpatialCore hb) :=
  UV.sourceUnitaryConjugate_hasCore (landauTransform hb)
    (realMultiplier spectralMeasure (landauEnergy b v)) smoothSpectralCore
    (UV.sourceL2Multiplier_real_selfAdjoint spectralMeasure (landauEnergy b v)
      (landauEnergy_measurable b v)).isClosed
    (smoothSpectralCore_hasCore b v)

end UV.RootMagneticSmoothCore

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the compact-smooth Landau graph-core audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticSmoothCore.amplitudeToLp_dense,
    `UV.RootMagneticSmoothCore.modeVector_ae,
    `UV.RootMagneticSmoothCore.smoothSpectralCore_dense,
    `UV.RootMagneticSmoothCore.weightedAmplitude_apply,
    `UV.RootMagneticSmoothCore.modeVector_mem_domain,
    `UV.RootMagneticSmoothCore.modeVector_image,
    `UV.RootMagneticSmoothCore.smoothSpectralCore_le_domain,
    `UV.RootMagneticSmoothCore.resolvedAmplitude_apply,
    `UV.RootMagneticSmoothCore.modeVector_resolvent,
    `UV.RootMagneticSmoothCore.smoothSpectralCore_shift_dense,
    `UV.RootMagneticSmoothCore.smoothSpectralCore_hasCore,
    `UV.RootMagneticSmoothCore.smoothSpatialCore_hasCore
  ]
  for name in roots do
    unless env.contains name do throwError "Missing compact-smooth Landau graph-core theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticSmoothCore).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticSmoothCore"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved compact-smooth Landau graph-core axiom {name}"
  Lean.logInfo m!"Compact-smooth Landau graph-core public roots: {roots.size}"
  Lean.logInfo m!"Compact-smooth Landau graph-core compiled declarations: {names.length}"
  Lean.logInfo m!"Compact-smooth Landau graph-core transitive axioms: {state.axioms.toList}"
