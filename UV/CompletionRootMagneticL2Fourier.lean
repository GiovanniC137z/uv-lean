import UV.CompletionRootMagneticPlancherel
import UV.ContinueOpeningGramTransport
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! The actual Fourier unitary of Lebesgue L², constructed from the
Schwartz Fourier integral. Compact continuous approximation, smoothing
and a fixed compact cutoff prove the required Schwartz density. The full
complex Gram identity then extends the Fourier map, and Fourier inversion
on Schwartz functions makes its range dense and hence onto.

Both sides use Lebesgue measure and mathlib's `2π` Fourier convention.
The physical wave-number dilation is a separate normalization step.
-/

noncomputable section
open scoped SchwartzMap
open MeasureTheory Filter Set Metric
open scoped FourierTransform InnerProductSpace ContDiff

namespace UV.RootMagneticL2Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

abbrev SpatialL2 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :=
  Lp ℂ 2 (volume : Measure V)

private theorem continuous_compact_schwartz_approx {μ : Measure V} [μ.HasTemperateGrowth]
    {g : V → ℂ}
    (hg : Continuous g) (hs : HasCompactSupport g) (hm : MemLp g 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(V, ℂ), HasCompactSupport (f : V → ℂ) ∧
      dist (hm.toLp g) (f.toLp 2 μ) < ε := by
  obtain ⟨R, hR, hSupport⟩ := hs.isCompact.isBounded.subset_closedBall_lt 0 (0 : V)
  let φ : ContDiffBump (0 : V) := ⟨R, R + 1, hR, by linarith⟩
  let p : V → ℂ := fun x => (φ x : ℂ)
  have hpSmooth : ContDiff ℝ ∞ p := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hpSupport : HasCompactSupport p :=
    φ.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  let ψ : 𝓢(V, ℂ) := hpSupport.toSchwartzMap hpSmooth
  let P : Lp ℂ 2 μ := ψ.toLp 2 μ
  let δ : ℝ := ε / (‖P‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδNorm : δ * ‖P‖ < ε := by
    calc
      _ < δ * (‖P‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε := by dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨u, huSmooth, huClose⟩ :=
    (hs.uniformContinuous_of_continuous hg).exists_contDiff_dist_le hδ
  have hpg (x : V) : p x * g x = g x := by
    by_cases hx : g x = 0
    · simp [hx]
    · have hφ : φ x = 1 :=
        φ.one_of_mem_closedBall (hSupport (subset_tsupport g hx))
      simp [p, hφ]
  let h : V → ℂ := fun x => p x * u x
  have hhSmooth : ContDiff ℝ ∞ h := hpSmooth.mul huSmooth
  have hhSupport : HasCompactSupport h := hpSupport.mul_right
  let f : 𝓢(V, ℂ) := hhSupport.toSchwartzMap hhSmooth
  let G : Lp ℂ 2 μ := hm.toLp g
  have hNorm : ‖f.toLp 2 μ - G‖ ≤ δ * ‖P‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (f.toLp 2 μ) G,
      f.coeFn_toLp 2 μ, hm.coeFn_toLp, ψ.coeFn_toLp 2 μ]
      with x hSub hf hg' hp
    rw [hSub, Pi.sub_apply, hf]
    change ‖f x - hm.toLp g x‖ ≤ δ * ‖ψ.toLp 2 μ x‖
    rw [hg', hp]
    change ‖p x * u x - g x‖ ≤ δ * ‖p x‖
    calc
      _ = ‖p x * (u x - g x)‖ := by rw [mul_sub, hpg]
      _ = ‖p x‖ * ‖u x - g x‖ := norm_mul _ _
      _ ≤ ‖p x‖ * δ :=
        mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (huClose x).le)
          (norm_nonneg _)
      _ = δ * ‖p x‖ := mul_comm _ _
  refine ⟨f, hhSupport, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact hNorm.trans_lt hδNorm

/-- Smooth compactly supported functions have dense image in actual L².
The regular temperate measure includes both Lebesgue and the explicitly
normalized physical momentum measure. -/
theorem compact_schwartz_toL2_dense (μ : Measure V) [μ.HasTemperateGrowth] [μ.Regular] :
    DenseRange (fun f : {f : 𝓢(V, ℂ) // HasCompactSupport (f : V → ℂ)} =>
      f.val.toLp 2 μ) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨g, hgSupport, hgClose, hgContinuous, hgMem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2 : ENNReal) ≠ ⊤) (ENNReal.ofReal_ne_zero_iff.mpr hη)
  let G : Lp ℂ 2 μ := hgMem.toLp g
  have hfClose : dist f G ≤ η := by
    rw [Lp.dist_def]
    have he : (fun x => f x - G x) =ᵐ[μ] fun x => f x - g x := by
      filter_upwards [hgMem.coeFn_toLp] with x hx
      rw [hx]
    change (eLpNorm (fun x => f x - G x) 2 μ).toReal ≤ η
    rw [eLpNorm_congr_ae he]
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgClose
    simpa only [ENNReal.toReal_ofReal hη.le] using hb
  obtain ⟨u, hus, hu⟩ := continuous_compact_schwartz_approx hgContinuous hgSupport hgMem hη
  refine ⟨⟨u, hus⟩, lt_of_le_of_lt (dist_triangle f G (u.toLp 2 μ)) ?_⟩
  calc
    _ < η + η := add_lt_add_of_le_of_lt hfClose hu
    _ = ε := by dsimp [η]; ring

/-- The actual Schwartz functions have dense image in Lebesgue L². -/
theorem schwartz_toL2_dense :
    DenseRange (fun f : 𝓢(V, ℂ) => f.toLp 2 (volume : Measure V)) := by
  apply (compact_schwartz_toL2_dense (volume : Measure V)).mono
  rintro _ ⟨f, rfl⟩
  exact ⟨f.val, rfl⟩

private theorem schwartz_span_total :
    Dense (Submodule.span ℂ
      (range (fun f : 𝓢(V, ℂ) => f.toLp 2 (volume : Measure V))) : Set (SpatialL2 V)) :=
  schwartz_toL2_dense.mono Submodule.subset_span

/-- The continuum Fourier unitary is constructed, with its action fixed
by the literal Fourier integral on the dense Schwartz core. -/
theorem l2_fourier_unitary_exists :
    ∃ U : SpatialL2 V ≃ₗᵢ[ℂ] SpatialL2 V,
      ∀ f : 𝓢(V, ℂ), U (f.toLp 2 volume) =
        (SchwartzMap.fourierTransformCLE ℂ f).toLp 2 volume := by
  let v := fun f : 𝓢(V, ℂ) => f.toLp 2 (volume : Measure V)
  let w := fun f : 𝓢(V, ℂ) =>
    (SchwartzMap.fourierTransformCLE ℂ f).toLp 2 (volume : Measure V)
  have hv : Dense (Submodule.span ℂ (range v) : Set (SpatialL2 V)) :=
    schwartz_span_total
  have hContain : range v ⊆ range w := by
    rintro _ ⟨f, rfl⟩
    refine ⟨(SchwartzMap.fourierTransformCLE ℂ).symm f, ?_⟩
    change ((SchwartzMap.fourierTransformCLE ℂ)
      ((SchwartzMap.fourierTransformCLE ℂ).symm f)).toLp 2 volume = f.toLp 2 volume
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hw : Dense (Submodule.span ℂ (range w) : Set (SpatialL2 V)) :=
    hv.mono (Submodule.span_mono hContain)
  exact UV.opening_gram_transport v w hv hw
    (fun f g => (UV.RootMagneticPlancherel.schwartz_fourier_l2_gram f g).symm)

def l2Fourier : SpatialL2 V ≃ₗᵢ[ℂ] SpatialL2 V :=
  Classical.choose (l2_fourier_unitary_exists (V := V))

theorem l2Fourier_schwartz (f : 𝓢(V, ℂ)) :
    l2Fourier (f.toLp 2 volume) =
      (SchwartzMap.fourierTransformCLE ℂ f).toLp 2 volume :=
  Classical.choose_spec (l2_fourier_unitary_exists (V := V)) f

/-- Inverse agreement follows from the already proved Schwartz inversion. -/
theorem l2Fourier_symm_schwartz (f : 𝓢(V, ℂ)) :
    l2Fourier.symm (f.toLp 2 volume) =
      ((SchwartzMap.fourierTransformCLE ℂ).symm f).toLp 2 volume := by
  apply l2Fourier.injective
  rw [LinearIsometryEquiv.apply_symm_apply, l2Fourier_schwartz,
    ContinuousLinearEquiv.apply_symm_apply]

theorem l2Fourier_schwartz_ae (f : 𝓢(V, ℂ)) :
    ⇑(l2Fourier (f.toLp 2 volume)) =ᵐ[volume] 𝓕 f := by
  rw [l2Fourier_schwartz]
  exact (SchwartzMap.fourierTransformCLE ℂ f).coeFn_toLp 2 volume

theorem l2Fourier_symm_schwartz_ae (f : 𝓢(V, ℂ)) :
    ⇑(l2Fourier.symm (f.toLp 2 volume)) =ᵐ[volume] 𝓕⁻ f := by
  rw [l2Fourier_symm_schwartz]
  simpa only [SchwartzMap.fourierTransformCLE_symm_apply] using
    ((SchwartzMap.fourierTransformCLE ℂ).symm f).coeFn_toLp 2 volume

/-- No choice of extension remains once the actual Schwartz values are fixed. -/
theorem l2Fourier_unique (U : SpatialL2 V ≃ₗᵢ[ℂ] SpatialL2 V)
    (hU : ∀ f : 𝓢(V, ℂ), U (f.toLp 2 volume) =
      (SchwartzMap.fourierTransformCLE ℂ f).toLp 2 volume) : U = l2Fourier :=
  UV.opening_gram_transport_unique
    (fun f : 𝓢(V, ℂ) => f.toLp 2 volume) schwartz_span_total U l2Fourier
    (fun f => (hU f).trans (l2Fourier_schwartz f).symm)

end UV.RootMagneticL2Fourier

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the continuum L2 Fourier proof audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticL2Fourier.compact_schwartz_toL2_dense,
    `UV.RootMagneticL2Fourier.schwartz_toL2_dense,
    `UV.RootMagneticL2Fourier.l2_fourier_unitary_exists,
    `UV.RootMagneticL2Fourier.l2Fourier_schwartz,
    `UV.RootMagneticL2Fourier.l2Fourier_symm_schwartz,
    `UV.RootMagneticL2Fourier.l2Fourier_schwartz_ae,
    `UV.RootMagneticL2Fourier.l2Fourier_symm_schwartz_ae,
    `UV.RootMagneticL2Fourier.l2Fourier_unique
  ]
  for name in roots do
    unless env.contains name do throwError "Missing continuum L2 Fourier theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticL2Fourier).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticL2Fourier"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved continuum L2 Fourier axiom {name}"
  Lean.logInfo m!"Continuum L2 Fourier public roots: {roots.size}"
  Lean.logInfo m!"Continuum L2 Fourier compiled declarations: {names.length}"
  Lean.logInfo m!"Continuum L2 Fourier transitive axioms: {state.axioms.toList}"
