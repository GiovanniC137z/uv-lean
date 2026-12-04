import UV.CompletionRootMagneticL2Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Physical wave-number normalization of the actual continuum L²
Fourier unitary. Dilation k ↦ k/(2π) is proved measure-preserving from
dk/(2π)^d to the cycles-frequency Lebesgue measure. The resulting unitary
acts on Schwartz functions by the literal kernel exp(-i ⟪x,k⟫), with no
additional amplitude factor and no assumed Fourier transfer identity.
-/

noncomputable section
open scoped SchwartzMap
open MeasureTheory Filter Set
open scoped FourierTransform InnerProductSpace

namespace UV.RootMagneticPhysicalFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def scaledMomentumMeasure (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (c : ℝ) : Measure V :=
  ENNReal.ofReal ((c ^ Module.finrank ℝ V)⁻¹) • volume

def dilationCoordinates (c : ℝ) (hc : c ≠ 0) : V ≃ᵐ V where
  toFun k := c⁻¹ • k
  invFun ξ := c • ξ
  left_inv k := by simp [smul_smul, hc]
  right_inv ξ := by simp [smul_smul, hc]
  measurable_toFun := continuous_id.const_smul c⁻¹ |>.measurable
  measurable_invFun := continuous_id.const_smul c |>.measurable

/-- The exact d-dimensional Jacobian supplies the source's momentum measure. -/
theorem dilationCoordinates_measurePreserving {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (dilationCoordinates (V := V) c hc.ne')
      (scaledMomentumMeasure V c) (volume : Measure V) := by
  refine ⟨(dilationCoordinates c hc.ne').measurable, ?_⟩
  change Measure.map (fun k : V => c⁻¹ • k)
    (ENNReal.ofReal ((c ^ Module.finrank ℝ V)⁻¹) • volume) = volume
  rw [Measure.map_smul, Measure.map_addHaar_smul volume (inv_ne_zero hc.ne')]
  simp only [inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hc.le _)]
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hc.le _))]
  simp [pow_ne_zero _ hc.ne']

private def coordinateLpEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  __ := Lp.compMeasurePreservingₗᵢ ℂ e he
  invFun := Lp.compMeasurePreserving e.symm he.symm
  left_inv f := by
    apply Lp.ext
    have hPull := he.symm.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f he)
    exact (Lp.coeFn_compMeasurePreserving _ he.symm).trans
      (hPull.trans (by simp [Function.comp_def]))
  right_inv f := by
    apply Lp.ext
    have hPull := he.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f he.symm)
    exact (Lp.coeFn_compMeasurePreserving _ he).trans
      (hPull.trans (by simp [Function.comp_def]))

def momentumDilation {c : ℝ} (hc : 0 < c) :
    UV.RootMagneticL2Fourier.SpatialL2 V ≃ₗᵢ[ℂ]
      Lp ℂ 2 (scaledMomentumMeasure V c) :=
  coordinateLpEquiv (dilationCoordinates c hc.ne')
    (dilationCoordinates_measurePreserving hc)

theorem momentumDilation_ae {c : ℝ} (hc : 0 < c)
    (f : UV.RootMagneticL2Fourier.SpatialL2 V) :
    ⇑(momentumDilation hc f) =ᵐ[scaledMomentumMeasure V c]
      fun k => f (c⁻¹ • k) :=
  Lp.coeFn_compMeasurePreserving f (dilationCoordinates_measurePreserving hc)

abbrev physicalMomentumMeasure (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : Measure V :=
  scaledMomentumMeasure V (2 * Real.pi)

instance physicalMomentumMeasure_regular : (physicalMomentumMeasure V).Regular := by
  change (ENNReal.ofReal (((2 * Real.pi) ^ Module.finrank ℝ V)⁻¹) •
    (volume : Measure V)).Regular
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

instance physicalMomentumMeasure_temperate : (physicalMomentumMeasure V).HasTemperateGrowth := by
  refine ⟨⟨(volume : Measure V).integrablePower, ?_⟩⟩
  exact (SchwartzMap.integrable_pow_neg_integrablePower (volume : Measure V)).smul_measure
    ENNReal.ofReal_ne_top

/-- The physical Fourier integral, with angular wave number k. -/
def physicalFourierIntegral (f : V → ℂ) (k : V) : ℂ :=
  ∫ x, Complex.exp (-((inner ℝ x k : ℝ) : ℂ) * Complex.I) * f x

/-- The phase normalization follows directly from the real inner product
and the nonzero constant 2π. -/
theorem physicalFourierIntegral_eq_cycles (f : V → ℂ) (k : V) :
    physicalFourierIntegral f k = 𝓕 f ((2 * Real.pi)⁻¹ • k) := by
  rw [physicalFourierIntegral, Real.fourierIntegral_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right, smul_eq_mul]
  have hPhase : -2 * Real.pi * ((2 * Real.pi)⁻¹ * inner ℝ x k) =
      -inner ℝ x k := by
    field_simp [Real.pi_ne_zero]
  rw [hPhase, Complex.ofReal_neg]

def physicalFourier : UV.RootMagneticL2Fourier.SpatialL2 V ≃ₗᵢ[ℂ]
    Lp ℂ 2 (physicalMomentumMeasure V) :=
  UV.RootMagneticL2Fourier.l2Fourier.trans
    (momentumDilation (by positivity : 0 < 2 * Real.pi))

/-- The constructed onto isometry has the manuscript's physical Fourier
integral as its representative on every Schwartz input. -/
theorem physicalFourier_schwartz_ae (f : 𝓢(V, ℂ)) :
    ⇑(physicalFourier (f.toLp 2 volume)) =ᵐ[physicalMomentumMeasure V]
      physicalFourierIntegral f := by
  have hc : 0 < 2 * Real.pi := by positivity
  have hPull := (dilationCoordinates_measurePreserving (V := V) hc).quasiMeasurePreserving.ae_eq_comp
      (UV.RootMagneticL2Fourier.l2Fourier_schwartz_ae f)
  filter_upwards [momentumDilation_ae hc
    (UV.RootMagneticL2Fourier.l2Fourier (f.toLp 2 volume)), hPull]
    with k hD hF
  change momentumDilation hc
    (UV.RootMagneticL2Fourier.l2Fourier (f.toLp 2 volume)) k = _
  change UV.RootMagneticL2Fourier.l2Fourier (f.toLp 2 volume) ((2 * Real.pi)⁻¹ • k) = 𝓕 (f : V → ℂ) ((2 * Real.pi)⁻¹ • k) at hF
  rw [hD, hF, physicalFourierIntegral_eq_cycles]

/-- The squared norm has exactly dk/(2π)^d on the momentum side. -/
theorem physicalFourier_schwartz_square_integral (f : 𝓢(V, ℂ)) :
    (∫ k, ‖physicalFourierIntegral f k‖ ^ 2 ∂physicalMomentumMeasure V) =
      ∫ x, ‖f x‖ ^ 2 := by
  have hEq := physicalFourier_schwartz_ae f
  have square_norm {μ : Measure V}
      (g : Lp ℂ 2 μ) : (∫ x, ‖g x‖ ^ 2 ∂μ) = ‖g‖ ^ 2 := by
    have h := congrArg Complex.re (L2.inner_def (𝕜 := ℂ) g g)
    change RCLike.re ⟪g, g⟫_ℂ = RCLike.re (∫ x, ⟪g x, g x⟫_ℂ ∂μ) at h
    rw [← integral_re (L2.integrable_inner g g)] at h
    simpa only [← @norm_sq_eq_re_inner ℂ] using h.symm
  rw [← integral_congr_ae (hEq.mono (fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h))]
  change (∫ k, ‖physicalFourier (f.toLp 2 volume) k‖ ^ 2 ∂physicalMomentumMeasure V) = _
  calc
    _ = ‖physicalFourier (V := V) (f.toLp 2 volume)‖ ^ 2 :=
      square_norm (μ := physicalMomentumMeasure V) (physicalFourier (V := V) (f.toLp 2 volume))
    _ = ‖f.toLp 2 volume‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
    _ = ∫ x : V, ‖f.toLp 2 volume x‖ ^ 2 := (square_norm (μ := volume) (f.toLp 2 volume)).symm
    _ = _ := integral_congr_ae ((f.coeFn_toLp 2 volume).mono
      (fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h))

/-- The Gaussian momentum integral includes the exact physical-frequency
Jacobian. Its later interpretation as a heat diagonal needs the separate
same-operator kernel proof. -/
theorem physical_gaussian_integral {t : ℝ} (ht : 0 < t) :
    (∫ k : V, Real.exp (-t * ‖k‖ ^ 2) ∂physicalMomentumMeasure V) =
      ((2 * Real.pi) ^ Module.finrank ℝ V)⁻¹ *
        (Real.pi / t) ^ (Module.finrank ℝ V / 2 : ℝ) := by
  rw [physicalMomentumMeasure, scaledMomentumMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm ht]

theorem physical_free_two_gaussian_integral {t : ℝ} (ht : 0 < t) :
    (∫ k : EuclideanSpace ℝ (Fin 2), Real.exp (-t * ‖k‖ ^ 2)
      ∂physicalMomentumMeasure (EuclideanSpace ℝ (Fin 2))) =
      1 / (4 * Real.pi * t) := by
  rw [physical_gaussian_integral ht]
  norm_num [finrank_euclideanSpace]
  field_simp [Real.pi_ne_zero, ht.ne']; ring

theorem physical_free_four_gaussian_integral {t : ℝ} (ht : 0 < t) :
    (∫ k : EuclideanSpace ℝ (Fin 4), Real.exp (-t * ‖k‖ ^ 2)
      ∂physicalMomentumMeasure (EuclideanSpace ℝ (Fin 4))) =
      1 / (4 * Real.pi * t) ^ 2 := by
  rw [physical_gaussian_integral ht]
  norm_num [finrank_euclideanSpace, Real.rpow_two]
  field_simp [Real.pi_ne_zero, ht.ne']; ring

end UV.RootMagneticPhysicalFourier

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the physical Fourier normalization audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticPhysicalFourier.dilationCoordinates_measurePreserving,
    `UV.RootMagneticPhysicalFourier.momentumDilation_ae,
    `UV.RootMagneticPhysicalFourier.physicalFourierIntegral_eq_cycles,
    `UV.RootMagneticPhysicalFourier.physicalFourier_schwartz_ae,
    `UV.RootMagneticPhysicalFourier.physicalFourier_schwartz_square_integral,
    `UV.RootMagneticPhysicalFourier.physical_gaussian_integral,
    `UV.RootMagneticPhysicalFourier.physical_free_two_gaussian_integral,
    `UV.RootMagneticPhysicalFourier.physical_free_four_gaussian_integral
  ]
  for name in roots do
    unless env.contains name do throwError "Missing physical Fourier normalization theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticPhysicalFourier).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticPhysicalFourier"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved physical Fourier normalization axiom {name}"
  Lean.logInfo m!"Physical Fourier normalization public roots: {roots.size}"
  Lean.logInfo m!"Physical Fourier normalization compiled declarations: {names.length}"
  Lean.logInfo m!"Physical Fourier normalization transitive axioms: {state.axioms.toList}"
