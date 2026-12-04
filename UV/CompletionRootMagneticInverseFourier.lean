import UV.CompletionRootMagneticSmoothCore

/-! The physical inverse Fourier integral on actual compact smooth
amplitudes, with the derived `dk/(2*pi)^d` measure. This identifies the
inverse of the constructed onto L² transform, rather than postulating an
inverse integral operator or its normalization.
-/

noncomputable section
open scoped SchwartzMap
open MeasureTheory Filter Set
open scoped FourierTransform InnerProductSpace ComplexConjugate ContDiff
open UV.RootMagneticPhysicalFourier

namespace UV.RootMagneticInverseFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def physicalInverseFourierIntegral (f : V → ℂ) (x : V) : ℂ :=
  ∫ k, Complex.exp ((inner ℝ x k : ℂ) * Complex.I) * f k
    ∂physicalMomentumMeasure V

private def cyclesCompact (f : 𝓢(V, ℂ)) (hf : HasCompactSupport (f : V → ℂ)) :
    𝓢(V, ℂ) := by
  let g : V → ℂ := fun ξ => f ((2 * Real.pi) • ξ)
  have hg : ContDiff ℝ ∞ g := (f.smooth ⊤).comp (contDiff_const.smul contDiff_id)
  have hs : HasCompactSupport g := by
    exact hf.comp_homeomorph
      (Homeomorph.smulOfNeZero (2 * Real.pi) (by positivity : 2 * Real.pi ≠ 0))
  exact hs.toSchwartzMap hg

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem cyclesCompact_apply (f : 𝓢(V, ℂ))
    (hf : HasCompactSupport (f : V → ℂ)) (ξ : V) :
    cyclesCompact f hf ξ = f ((2 * Real.pi) • ξ) := rfl

private theorem dilation_cyclesCompact (f : 𝓢(V, ℂ))
    (hf : HasCompactSupport (f : V → ℂ)) :
    momentumDilation (by positivity : 0 < 2 * Real.pi)
      ((cyclesCompact f hf).toLp 2 volume) =
        f.toLp 2 (physicalMomentumMeasure V) := by
  have hc : 0 < 2 * Real.pi := by positivity
  have hPull := (dilationCoordinates_measurePreserving (V := V) hc).quasiMeasurePreserving.ae_eq_comp
    ((cyclesCompact f hf).coeFn_toLp 2 volume)
  apply Lp.ext
  filter_upwards [momentumDilation_ae hc ((cyclesCompact f hf).toLp 2 volume),
    hPull, f.coeFn_toLp 2 (physicalMomentumMeasure V)] with k hd hg hf'
  change (cyclesCompact f hf).toLp 2 volume ((2 * Real.pi)⁻¹ • k) =
    cyclesCompact f hf ((2 * Real.pi)⁻¹ • k) at hg
  rw [hd, hg, hf', cyclesCompact_apply]
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- The physical inverse phase and measure follow from the same proved
dilation as the forward transform; no convention is silently changed. -/
theorem inverse_cycles_eq_physical (f : 𝓢(V, ℂ))
    (hf : HasCompactSupport (f : V → ℂ)) (x : V) :
    𝓕⁻ (cyclesCompact f hf) x = physicalInverseFourierIntegral f x := by
  have hc : 0 < 2 * Real.pi := by positivity
  have he := dilationCoordinates_measurePreserving (V := V) hc
  have h := he.symm.integral_comp'
    (fun k : V => Complex.exp ((inner ℝ x k : ℂ) * Complex.I) * f k)
  rw [physicalInverseFourierIntegral, ← h, Real.fourierIntegralInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  change Complex.exp _ * cyclesCompact f hf ξ =
    Complex.exp ((inner ℝ x ((2 * Real.pi) • ξ) : ℂ) * Complex.I) *
      f ((2 * Real.pi) • ξ)
  rw [cyclesCompact_apply, real_inner_smul_right, real_inner_comm ξ x]

/-- The constructed inverse L² transform has the literal normalized
inverse Fourier integral on every compact smooth amplitude. -/
theorem physicalFourier_symm_compact_ae (f : 𝓢(V, ℂ))
    (hf : HasCompactSupport (f : V → ℂ)) :
    ⇑(physicalFourier.symm (f.toLp 2 (physicalMomentumMeasure V))) =ᵐ[volume]
      physicalInverseFourierIntegral f := by
  have hL2 : physicalFourier.symm (f.toLp 2 (physicalMomentumMeasure V)) =
      UV.RootMagneticL2Fourier.l2Fourier.symm ((cyclesCompact f hf).toLp 2 volume) := by
    apply physicalFourier.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change f.toLp 2 (physicalMomentumMeasure V) =
      momentumDilation (by positivity : 0 < 2 * Real.pi)
        (UV.RootMagneticL2Fourier.l2Fourier
          (UV.RootMagneticL2Fourier.l2Fourier.symm ((cyclesCompact f hf).toLp 2 volume)))
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (dilation_cyclesCompact f hf).symm
  rw [hL2]
  exact (UV.RootMagneticL2Fourier.l2Fourier_symm_schwartz_ae (cyclesCompact f hf)).trans
    (Eventually.of_forall (inverse_cycles_eq_physical f hf))

/-- The literal inverse integral of a compact smooth amplitude is a
genuine Schwartz function; this supplies actual spatial differential
tests for the zero-field operator. -/
def inverseCompactSchwartz (f : 𝓢(V, ℂ))
    (hf : HasCompactSupport (f : V → ℂ)) : 𝓢(V, ℂ) :=
  (SchwartzMap.fourierTransformCLE ℂ).symm (cyclesCompact f hf)

theorem inverseCompactSchwartz_apply (f : 𝓢(V, ℂ))
    (hf : HasCompactSupport (f : V → ℂ)) (x : V) :
    inverseCompactSchwartz f hf x = physicalInverseFourierIntegral f x := by
  simpa only [inverseCompactSchwartz, SchwartzMap.fourierTransformCLE_symm_apply] using
    inverse_cycles_eq_physical f hf x

theorem inverseCompactSchwartz_toLp (f : 𝓢(V, ℂ))
    (hf : HasCompactSupport (f : V → ℂ)) :
    (inverseCompactSchwartz f hf).toLp 2 volume =
      physicalFourier.symm (f.toLp 2 (physicalMomentumMeasure V)) := by
  apply Lp.ext
  filter_upwards [(inverseCompactSchwartz f hf).coeFn_toLp 2 volume,
    physicalFourier_symm_compact_ae f hf] with x hx hy
  rw [hx, hy, inverseCompactSchwartz_apply]

theorem physicalInverseFourier_compact_memLp (f : 𝓢(V, ℂ))
    (hf : HasCompactSupport (f : V → ℂ)) :
    MemLp (physicalInverseFourierIntegral f) 2 (volume : Measure V) :=
  MemLp.ae_eq (physicalFourier_symm_compact_ae f hf) (Lp.memLp _)

theorem physicalInverseFourier_compact_square_integral (f : 𝓢(V, ℂ))
    (hf : HasCompactSupport (f : V → ℂ)) :
    (∫ x, ‖physicalInverseFourierIntegral f x‖ ^ 2) =
      ∫ k, ‖f k‖ ^ 2 ∂physicalMomentumMeasure V := by
  have h := physicalFourier_symm_compact_ae f hf
  rw [← integral_congr_ae (h.mono (fun _ he => congrArg (fun z : ℂ => ‖z‖ ^ 2) he)),
    UV.RootMagneticProductL2.integral_square_norm,
    LinearIsometryEquiv.norm_map,
    ← UV.RootMagneticProductL2.integral_square_norm]
  exact integral_congr_ae ((f.coeFn_toLp 2 (physicalMomentumMeasure V)).mono
    (fun _ he => congrArg (fun z : ℂ => ‖z‖ ^ 2) he))

/-- The inverse integral has the actual unitary pairing against every
L² test, which allows its use in product-space Fubini arguments. -/
theorem physicalInverseFourier_compact_pairing (f : 𝓢(V, ℂ))
    (hf : HasCompactSupport (f : V → ℂ)) (v : Lp ℂ 2 (volume : Measure V)) :
    (∫ y, conj (v y) * physicalInverseFourierIntegral f y) =
      ∫ k, conj (physicalFourier v k) * f k ∂physicalMomentumMeasure V := by
  let F := f.toLp 2 (physicalMomentumMeasure V)
  have hLeft : (∫ y, conj (v y) * physicalInverseFourierIntegral f y) =
      ⟪v, physicalFourier.symm F⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [physicalFourier_symm_compact_ae f hf] with y hy
    rw [hy, RCLike.inner_apply, mul_comm]
  rw [hLeft, ← physicalFourier.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 (physicalMomentumMeasure V)] with k hk
  rw [hk, RCLike.inner_apply, mul_comm]

end UV.RootMagneticInverseFourier

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the normalized inverse Fourier audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticInverseFourier.inverse_cycles_eq_physical,
    `UV.RootMagneticInverseFourier.physicalFourier_symm_compact_ae,
    `UV.RootMagneticInverseFourier.inverseCompactSchwartz_apply,
    `UV.RootMagneticInverseFourier.inverseCompactSchwartz_toLp,
    `UV.RootMagneticInverseFourier.physicalInverseFourier_compact_memLp,
    `UV.RootMagneticInverseFourier.physicalInverseFourier_compact_square_integral,
    `UV.RootMagneticInverseFourier.physicalInverseFourier_compact_pairing
  ]
  for name in roots do
    unless env.contains name do throwError "Missing normalized inverse Fourier theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticInverseFourier).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticInverseFourier"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved normalized inverse Fourier axiom {name}"
  Lean.logInfo m!"Normalized inverse Fourier public roots: {roots.size}"
  Lean.logInfo m!"Normalized inverse Fourier compiled declarations: {names.length}"
  Lean.logInfo m!"Normalized inverse Fourier transitive axioms: {state.axioms.toList}"
