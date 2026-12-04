import UV.CompletionRootMagneticInverseFourier
import UV.CompletionRootMagneticDifferentialCore

/-! Literal representatives for the compact-smooth Landau core.
The partial Fourier representative is derived from the inverse centre
shift and Hermite basis. The spatial inverse integral is continuous and
belongs to actual product L² by fibre Plancherel and Fubini.

Fubini and the full unitary pairing then identify this spatial integral
with the inverse product unitary itself. Its literal differential action
remains a separate endpoint; no action identity is assumed below.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped InnerProductSpace ComplexConjugate ContDiff
open UV.RootMagneticPhysicalFourier UV.RootMagneticInverseFourier
open UV.RootMagneticProductL2 UV.RootMagneticLandauTransform
open UV.RootMagneticSpatialGraph UV.RootMagneticSmoothCore

namespace UV.RootMagneticCoreRepresentatives

theorem normalizedMode_smooth (b : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (UV.RootMagnetic.normalizedLandauMode b n) := by
  change ContDiff ℝ ∞ (fun x => (UV.RootMagnetic.realLandauMode b n x : ℂ))
  exact Complex.ofRealCLM.contDiff.comp ((UV.RootMagnetic.real_mode_smooth b n).of_le le_top)

def preFourierCore {b : ℝ} (hb : b ≠ 0) (n : ℕ) (f : CompactAmplitude) :
    PartialMomentumCarrier :=
  (centreShift (physicalMomentumMeasure Transverse) (fun k : Transverse => k 0 / b)
    (by fun_prop)).symm
      (pureTensor volume (physicalMomentumMeasure Transverse)
        (landauBasis (abs_pos.mpr hb) n) (amplitudeToLp f))

def spatialCoreVector {b : ℝ} (hb : b ≠ 0) (n : ℕ) (f : CompactAmplitude) : SpatialCarrier :=
  (landauTransform hb).symm (modeVector n f)

theorem partialFourier_spatialCoreVector {b : ℝ} (hb : b ≠ 0) (n : ℕ)
    (f : CompactAmplitude) :
    partialPhysicalFourier hb (spatialCoreVector hb n f) = preFourierCore hb n f := by
  apply ((centreShift (physicalMomentumMeasure Transverse)
    (fun k : Transverse => k 0 / b) (by fun_prop)).trans
      (hermiteExpansion (physicalMomentumMeasure Transverse) (abs_pos.mpr hb))).injective
  change landauTransform hb ((landauTransform hb).symm (modeVector n f)) =
    hermiteExpansion (physicalMomentumMeasure Transverse) (abs_pos.mpr hb)
      (centreShift (physicalMomentumMeasure Transverse) (fun k : Transverse => k 0 / b)
        (by fun_prop) (preFourierCore hb n f))
  rw [LinearIsometryEquiv.apply_symm_apply]
  unfold preFourierCore
  rw [LinearIsometryEquiv.apply_symm_apply, hermiteExpansion_pureTensor]
  rfl

def preCoreFunction (b : ℝ) (n : ℕ) (f : CompactAmplitude) (p : ℝ × Transverse) : ℂ :=
  UV.RootMagnetic.normalizedLandauMode |b| n (p.1 + p.2 0 / b) * f.val p.2

theorem preCoreFunction_continuous (b : ℝ) (n : ℕ) (f : CompactAmplitude) :
    Continuous (preCoreFunction b n f) := by
  have hψ := (normalizedMode_smooth |b| n).continuous
  have hf := f.val.continuous
  unfold preCoreFunction
  fun_prop

theorem preFourierCore_ae {b : ℝ} (hb : b ≠ 0) (n : ℕ) (f : CompactAmplitude) :
    ⇑(preFourierCore hb n f) =ᵐ[(volume : Measure ℝ).prod (physicalMomentumMeasure Transverse)]
      preCoreFunction b n f := by
  let ν := physicalMomentumMeasure Transverse
  let σ : Transverse → ℝ := fun k => k 0 / b
  have hσ : Measurable σ := by dsimp [σ]; fun_prop
  let H := pureTensor volume ν (landauBasis (abs_pos.mpr hb) n) (amplitudeToLp f)
  have hB := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := ν)).ae_eq_comp (landauBasis_ae (abs_pos.mpr hb) n)
  have hf := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
    (ν := ν)).ae_eq_comp (f.val.coeFn_toLp 2 ν)
  have hH : ⇑H =ᵐ[(volume : Measure ℝ).prod ν]
      fun p => UV.RootMagnetic.normalizedLandauMode |b| n p.1 * f.val p.2 := by
    filter_upwards [pureTensor_ae volume ν (landauBasis (abs_pos.mpr hb) n)
      (amplitudeToLp f), hB, hf] with p hTensor hMode hAmp
    simp only [Function.comp_apply] at hMode hAmp
    change ((amplitudeToLp f) p.2) = f.val p.2 at hAmp
    rw [hTensor, hMode, hAmp]
  have hPull := (centreCoordinates_measurePreserving ν σ hσ).symm.quasiMeasurePreserving.ae_eq_comp hH
  exact (centreShift_symm_ae ν σ hσ H).trans hPull

theorem preCoreFunction_memLp {b : ℝ} (hb : b ≠ 0) (n : ℕ) (f : CompactAmplitude) :
    MemLp (preCoreFunction b n f) 2
      ((volume : Measure ℝ).prod (physicalMomentumMeasure Transverse)) :=
  MemLp.ae_eq (preFourierCore_ae hb n f) (Lp.memLp _)

def momentumSection (b : ℝ) (n : ℕ) (f : CompactAmplitude) (x : ℝ) : CompactAmplitude := by
  let g : Transverse → ℂ := fun k => preCoreFunction b n f (x, k)
  have hg : ContDiff ℝ ∞ g :=
    ((normalizedMode_smooth |b| n).comp (by fun_prop)).mul (f.val.smooth ⊤)
  have hs : HasCompactSupport g := f.property.mul_left
  exact ⟨hs.toSchwartzMap hg, hs⟩

theorem momentumSection_apply (b : ℝ) (n : ℕ) (f : CompactAmplitude)
    (x : ℝ) (k : Transverse) :
    (momentumSection b n f x).val k = preCoreFunction b n f (x, k) := rfl

def spatialCoreFunction (b : ℝ) (n : ℕ) (f : CompactAmplitude) (p : ℝ × Transverse) : ℂ :=
  physicalInverseFourierIntegral (momentumSection b n f p.1).val p.2

theorem spatialCoreFunction_formula (b : ℝ) (n : ℕ) (f : CompactAmplitude)
    (x : ℝ) (y : Transverse) :
    spatialCoreFunction b n f (x, y) =
      ∫ k, Complex.exp ((inner ℝ y k : ℂ) * Complex.I) *
        (UV.RootMagnetic.normalizedLandauMode |b| n (x + k 0 / b) * f.val k)
          ∂physicalMomentumMeasure Transverse := rfl

theorem spatialCoreFunction_continuous (b : ℝ) (n : ℕ) (f : CompactAmplitude) :
    Continuous (spatialCoreFunction b n f) := by
  let F : (ℝ × Transverse) → Transverse → ℂ := fun p k =>
    Complex.exp ((inner ℝ p.2 k : ℂ) * Complex.I) * preCoreFunction b n f (p.1, k)
  have hF : Continuous F.uncurry := by
    have hψ := (normalizedMode_smooth |b| n).continuous
    have hf := f.val.continuous
    dsimp [F, Function.uncurry, preCoreFunction]
    fun_prop
  have hs (p : ℝ × Transverse) (k : Transverse) (_ : p ∈ (univ : Set (ℝ × Transverse)))
      (hk : k ∉ tsupport (f.val : Transverse → ℂ)) : F p k = 0 := by
    simp only [F, preCoreFunction, image_eq_zero_of_notMem_tsupport hk, mul_zero]
  have h := continuousOn_integral_of_compact_support
    (μ := physicalMomentumMeasure Transverse) f.property hF.continuousOn hs
  exact continuousOn_univ.mp h

theorem spatialCoreFunction_memLp {b : ℝ} (hb : b ≠ 0) (n : ℕ) (f : CompactAmplitude) :
    MemLp (spatialCoreFunction b n f) 2
      ((volume : Measure ℝ).prod (volume : Measure Transverse)) := by
  have hG := (spatialCoreFunction_continuous b n f).aestronglyMeasurable
    (μ := (volume : Measure ℝ).prod (volume : Measure Transverse))
  apply (memLp_two_iff_integrable_sq_norm hG).mpr
  apply (integrable_prod_iff (hG.norm.pow 2)).mpr
  constructor
  · filter_upwards with x
    exact (physicalInverseFourier_compact_memLp
      (momentumSection b n f x).val (momentumSection b n f x).property).integrable_norm_pow
        (p := 2) (by norm_num)
  · have hP := (preCoreFunction_memLp hb n f).integrable_norm_pow (p := 2) (by norm_num)
    have hOuter := hP.integral_prod_left
    have hfun : (fun x : ℝ => ∫ y : Transverse, ‖‖spatialCoreFunction b n f (x, y)‖ ^ 2‖) =
        fun x : ℝ => ∫ k, ‖preCoreFunction b n f (x, k)‖ ^ 2
          ∂physicalMomentumMeasure Transverse := by
      funext x
      have hsq (z : ℂ) : ‖‖z‖ ^ 2‖ = ‖z‖ ^ 2 :=
        Real.norm_of_nonneg (sq_nonneg ‖z‖)
      simp_rw [hsq]
      exact physicalInverseFourier_compact_square_integral
        (momentumSection b n f x).val (momentumSection b n f x).property
    change Integrable (fun x : ℝ => ∫ y : Transverse, ‖‖spatialCoreFunction b n f (x, y)‖ ^ 2‖) volume
    rw [hfun]
    exact hOuter

/-- The inverse Landau transform of every core generator has the actual
normalized spatial Fourier integral as its representative. Both its L²
membership and this identification are proved, not stipulated. -/
theorem spatialCoreVector_ae {b : ℝ} (hb : b ≠ 0) (n : ℕ) (f : CompactAmplitude) :
    ⇑(spatialCoreVector hb n f) =ᵐ[(volume : Measure ℝ).prod (volume : Measure Transverse)]
      spatialCoreFunction b n f := by
  let G : SpatialCarrier := (spatialCoreFunction_memLp hb n f).toLp (spatialCoreFunction b n f)
  let P := preFourierCore hb n f
  have hG : ⇑G =ᵐ[(volume : Measure ℝ).prod (volume : Measure Transverse)]
      spatialCoreFunction b n f := (spatialCoreFunction_memLp hb n f).coeFn_toLp
  have hGs := ae_ae_of_ae_prod hG
  have hPs := ae_ae_of_ae_prod (preFourierCore_ae hb n f)
  have hPair (u : Lp ℂ 2 (volume : Measure ℝ))
      (v : Lp ℂ 2 (volume : Measure Transverse)) :
      ⟪pureTensor volume volume u v, G⟫_ℂ =
        ⟪pureTensor volume (physicalMomentumMeasure Transverse) u (physicalFourier v), P⟫_ℂ := by
    rw [pureTensor_inner_second_integral, pureTensor_inner_second_integral]
    apply integral_congr_ae
    filter_upwards [hGs, hPs] with x hxG hxP
    congr 1
    calc
      _ = ∫ y, conj (v y) * physicalInverseFourierIntegral
          (momentumSection b n f x).val y := by
        apply integral_congr_ae
        filter_upwards [hxG] with y hy
        rw [hy]
        rfl
      _ = ∫ k, conj (physicalFourier v k) * (momentumSection b n f x).val k
          ∂physicalMomentumMeasure Transverse :=
        physicalInverseFourier_compact_pairing (momentumSection b n f x).val
          (momentumSection b n f x).property v
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hxP] with k hk
        rw [hk]
        rfl
  have hEq : G = spatialCoreVector hb n f := by
    apply eq_of_pureTensor_inner volume volume (landauBasis (abs_pos.mpr hb))
    intro u v
    rw [hPair]
    have h := (partialPhysicalFourier hb).inner_map_map
      (pureTensor volume volume u v) (spatialCoreVector hb n f)
    rw [partialPhysicalFourier_pureTensor, partialFourier_spatialCoreVector] at h
    exact h
  rw [← hEq]
  exact hG

end UV.RootMagneticCoreRepresentatives

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the literal Landau core-representative audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticCoreRepresentatives.normalizedMode_smooth,
    `UV.RootMagneticCoreRepresentatives.partialFourier_spatialCoreVector,
    `UV.RootMagneticCoreRepresentatives.preCoreFunction_continuous,
    `UV.RootMagneticCoreRepresentatives.preFourierCore_ae,
    `UV.RootMagneticCoreRepresentatives.preCoreFunction_memLp,
    `UV.RootMagneticCoreRepresentatives.momentumSection_apply,
    `UV.RootMagneticCoreRepresentatives.spatialCoreFunction_formula,
    `UV.RootMagneticCoreRepresentatives.spatialCoreFunction_continuous,
    `UV.RootMagneticCoreRepresentatives.spatialCoreFunction_memLp,
    `UV.RootMagneticCoreRepresentatives.spatialCoreVector_ae
  ]
  for name in roots do
    unless env.contains name do throwError "Missing literal Landau core-representative theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticCoreRepresentatives).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticCoreRepresentatives"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved literal Landau core-representative axiom {name}"
  Lean.logInfo m!"Literal Landau core-representative public roots: {roots.size}"
  Lean.logInfo m!"Literal Landau core-representative compiled declarations: {names.length}"
  Lean.logInfo m!"Literal Landau core-representative transitive axioms: {state.axioms.toList}"
