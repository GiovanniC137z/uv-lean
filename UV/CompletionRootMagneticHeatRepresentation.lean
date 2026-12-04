import UV.CompletionRootMagneticHeatRows

/-! Identification of the explicitly constructed half-time rows with
the actual spatial heat operator. Compact smooth Landau vectors give
literal inverse-integral formulas; their proved density and an actual
L²-to-almost-everywhere subsequence argument extend the formula to every
spatial L² input.
-/

noncomputable section
open scoped NNReal
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
open UV.RootMagneticPhysicalFourier UV.RootMagneticLandauTransform
open UV.RootMagneticSpatialGraph UV.RootMagneticSmoothCore
open UV.RootMagneticCoreRepresentatives UV.RootMagneticDifferentialClosure
open UV.RootMagneticHeatSemigroup UV.RootMagneticHeatRows

namespace UV.RootMagneticHeatRepresentation

def heatAmplitude (b v τ : ℝ) (n : ℕ) (f : CompactAmplitude) : CompactAmplitude := by
  let g : Transverse → ℂ := fun k =>
    (Real.exp (-τ * landauEnergy b v (n, k)) : ℂ) * f.val k
  have hE : ContDiff ℝ ∞ (fun k : Transverse => landauEnergy b v (n, k)) := by
    unfold landauEnergy UV.RootMagnetic.landauLevel
    dsimp only
    fun_prop
  have hg : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hE).exp).mul (f.val.smooth ⊤)
  have hs : HasCompactSupport g := f.property.mul_left
  exact ⟨hs.toSchwartzMap hg, hs⟩

theorem heatAmplitude_apply (b v τ : ℝ) (n : ℕ) (f : CompactAmplitude) (k : Transverse) :
    (heatAmplitude b v τ n f).val k =
      (Real.exp (-τ * landauEnergy b v (n, k)) : ℂ) * f.val k := rfl

theorem spectralHeat_mode (b v : ℝ) (τ : ℝ≥0) (n : ℕ) (f : CompactAmplitude) :
    spectralHeat spectralMeasure (landauEnergy b v)
      (landauEnergy_measurable b v) (landauEnergy_nonneg b v) τ (modeVector n f) =
        modeVector n (heatAmplitude b v τ n f) := by
  apply Lp.ext
  filter_upwards [spectralHeat_ae spectralMeasure (landauEnergy b v)
    (landauEnergy_measurable b v) (landauEnergy_nonneg b v) τ (modeVector n f),
    modeVector_ae n f, modeVector_ae n (heatAmplitude b v τ n f)] with z hh hf hg
  rw [hh, hf, hg]
  rcases z with ⟨m, k⟩
  by_cases hm : m = n
  · subst m
    simp [heatAmplitude_apply]
  · simp only [hm, if_false, mul_zero]

theorem spatialHeat_core {b : ℝ} (hb : b ≠ 0) (v : ℝ) (τ : ℝ≥0)
    (n : ℕ) (f : CompactAmplitude) :
    spatialHeat hb v τ (spatialCoreVector hb n f) =
      spatialCoreVector hb n (heatAmplitude b v τ n f) := by
  change (landauTransform hb).symm
    (spectralHeat spectralMeasure (landauEnergy b v)
      (landauEnergy_measurable b v) (landauEnergy_nonneg b v) τ
        (landauTransform hb ((landauTransform hb).symm (modeVector n f)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, spectralHeat_mode]
  rfl

private theorem spectralRow_inner_mode {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (p : ℝ × Transverse) (n : ℕ) (f : CompactAmplitude) :
    ⟪spectralRow hb ht v p, modeVector n f⟫_ℂ =
      spatialCoreFunction b n (heatAmplitude b v (t / 2) n f) p := by
  let Q : SpectralPoint → ℂ := fun z => if z.1 = n then
    Complex.exp ((inner ℝ p.2 z.2 : ℂ) * Complex.I) *
      (UV.RootMagnetic.normalizedLandauMode |b| n (p.1 + z.2 0 / b) *
        ((Real.exp (-(t / 2) * landauEnergy b v (n, z.2)) : ℂ) * f.val z.2)) else 0
  have he : (fun z => ⟪spectralRow hb ht v p z, modeVector n f z⟫_ℂ) =ᵐ[spectralMeasure] Q := by
    filter_upwards [spectralRow_ae hb ht v p, modeVector_ae n f] with z hr hf
    rw [hr, hf, RCLike.inner_apply]
    rcases z with ⟨m, k⟩
    by_cases hm : m = n
    · subst m
      simp only [Q, if_pos rfl, heatSpectralRow, map_mul, RingHomCompTriple.comp_apply,
        Complex.conj_ofReal]
      simp
      ring
    · simp only [Q, hm, if_false, zero_mul]
  have hI : Integrable Q spectralMeasure :=
    (L2.integrable_inner (𝕜 := ℂ) (spectralRow hb ht v p) (modeVector n f)).congr he
  rw [L2.inner_def, integral_congr_ae he, integral_prod _ hI]
  have hinner (m : ℕ) :
      (∫ k, Q (m, k) ∂physicalMomentumMeasure Transverse) =
        if m = n then spatialCoreFunction b n (heatAmplitude b v (t / 2) n f) p else 0 := by
    by_cases hm : m = n
    · subst m
      simp only [Q, if_pos rfl]
      rfl
    · simp only [Q, hm, if_false, integral_zero]
  simp_rw [hinner]
  have hind (m : ℕ) : (if m = n then spatialCoreFunction b n (heatAmplitude b v (t / 2) n f) p else 0) =
      ({n} : Set ℕ).indicator (fun _ => spatialCoreFunction b n (heatAmplitude b v (t / 2) n f) p) m := by
    by_cases h : m = n <;> simp [h]
  simp_rw [hind]
  rw [integral_indicator (measurableSet_singleton n), integral_singleton]
  simp

theorem spatialRow_inner_core {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (p : ℝ × Transverse) (n : ℕ) (f : CompactAmplitude) :
    ⟪spatialRow hb ht v p, spatialCoreVector hb n f⟫_ℂ =
      spatialCoreFunction b n (heatAmplitude b v (t / 2) n f) p := by
  rw [spatialRow, spatialCoreVector, LinearIsometryEquiv.inner_map_map]
  exact spectralRow_inner_mode hb ht v p n f

def halfTime {t : ℝ} (ht : 0 < t) : ℝ≥0 := ⟨t / 2, (half_pos ht).le⟩

private def representedVectors {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ) :
    Submodule ℂ SpatialCarrier where
  carrier := {f | ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure Transverse),
    spatialHeat hb v (halfTime ht) f p = ⟪spatialRow hb ht v p, f⟫_ℂ}
  zero_mem' := by
    have hz := Lp.coeFn_zero ℂ 2 ((volume : Measure ℝ).prod (volume : Measure Transverse))
    filter_upwards [hz] with p hp
    simpa only [map_zero, inner_zero_right] using hp
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, Lp.coeFn_add (spatialHeat hb v (halfTime ht) f)
      (spatialHeat hb v (halfTime ht) g)] with p hpf hpg hsum
    simp only [map_add, inner_add_right, Pi.add_apply, hsum, hpf, hpg]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf, Lp.coeFn_smul c (spatialHeat hb v (halfTime ht) f)] with p hpf hsmul
    simp only [map_smul, inner_smul_right, Pi.smul_apply, smul_eq_mul, hsmul, hpf]

private theorem core_represented {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) : literalCoreSpan hb ≤ representedVectors hb ht v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨n, f⟩, rfl⟩
  change ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure Transverse),
    spatialHeat hb v (halfTime ht) (literalCoreVector hb n f) p =
      ⟪spatialRow hb ht v p, literalCoreVector hb n f⟫_ℂ
  rw [literalCoreVector_eq, spatialHeat_core]
  filter_upwards [spatialCoreVector_ae hb n (heatAmplitude b v (t / 2) n f)] with p hp
  exact hp.trans (spatialRow_inner_core hb ht v p n f).symm

theorem literalCoreSpan_dense {b : ℝ} (hb : b ≠ 0) :
    Dense (literalCoreSpan hb : Set SpatialCarrier) := by
  have hd := (landauTransform hb).symm.surjective.denseRange.dense_image
    (landauTransform hb).symm.continuous smoothSpectralCore_dense
  have he : (landauTransform hb).symm '' (smoothSpectralCore : Set LandauCarrier) =
      (literalCoreSpan hb : Set SpatialCarrier) := by
    rw [literalCoreSpan_eq_smooth]
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      change landauTransform hb ((landauTransform hb).symm g) ∈ smoothSpectralCore
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hg
    · intro hf
      exact ⟨landauTransform hb f, hf, LinearIsometryEquiv.symm_apply_apply _ _⟩
  rwa [he] at hd

/-- Every actual heat output has the row-pairing representative. The
extension uses the proved dense core, continuity of the heat CLM, and a
countable almost-everywhere subsequence; it assumes no kernel formula. -/
theorem spatialHeat_half_row_ae {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (f : SpatialCarrier) :
    ⇑(spatialHeat hb v (halfTime ht) f) =ᵐ[(volume : Measure ℝ).prod (volume : Measure Transverse)]
      fun p => ⟪spatialRow hb ht v p, f⟫_ℂ := by
  obtain ⟨c, hc, hlim⟩ := mem_closure_iff_seq_limit.mp (literalCoreSpan_dense hb f)
  have hHeat := ((spatialHeat hb v (halfTime ht)).continuous.tendsto f).comp hlim
  obtain ⟨s, hs, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hHeat).exists_seq_tendsto_ae
  have hRep : ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure Transverse),
      ∀ n : ℕ, spatialHeat hb v (halfTime ht) (c (s n)) p =
        ⟪spatialRow hb ht v p, c (s n)⟫_ℂ :=
    ae_all_iff.mpr (fun n => core_represented hb ht v (hc (s n)))
  filter_upwards [hAE, hRep] with p hp hrep
  have hpair := ((innerSL ℂ (spatialRow hb ht v p)).continuous.tendsto f).comp
    (hlim.comp hs.tendsto_atTop)
  exact tendsto_nhds_unique hp (hpair.congr (fun n => (hrep n).symm))

end UV.RootMagneticHeatRepresentation

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the magnetic heat representation audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticHeatRepresentation.heatAmplitude_apply,
    `UV.RootMagneticHeatRepresentation.spectralHeat_mode,
    `UV.RootMagneticHeatRepresentation.spatialHeat_core,
    `UV.RootMagneticHeatRepresentation.spatialRow_inner_core,
    `UV.RootMagneticHeatRepresentation.literalCoreSpan_dense,
    `UV.RootMagneticHeatRepresentation.spatialHeat_half_row_ae
  ]
  for name in roots do
    unless env.contains name do throwError "Missing magnetic heat representation theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticHeatRepresentation).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticHeatRepresentation"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved magnetic heat representation axiom {name}"
  Lean.logInfo m!"Magnetic heat representation public roots: {roots.size}"
  Lean.logInfo m!"Magnetic heat representation compiled declarations: {names.length}"
  Lean.logInfo m!"Magnetic heat representation transitive axioms: {state.axioms.toList}"
