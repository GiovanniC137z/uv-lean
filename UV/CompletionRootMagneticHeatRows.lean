import UV.CompletionRootMagneticHeatGenerator
import UV.CompletionRootMagneticMomentumSplit

/-! Genuine half-time spectral rows and their finite squared norms.
The row norm is evaluated by Tonelli, the already proved actual Hermite
fibre diagonal, and the physically normalized free Gaussian integral.
It is computed at each spatial point, with no substitution of an
almost-everywhere two-point identity onto the diagonal.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
open UV.RootMagneticPhysicalFourier UV.RootMagneticLandauTransform
open UV.RootMagneticSpatialGraph UV.RootMagneticMomentumSplit
open UV.RootMagneticCoreRepresentatives

namespace UV.RootMagneticHeatRows

def scalarHeatDensity (b v t : ℝ) : ℝ :=
  Real.exp (-t * v ^ 2) * UV.ContinueNormalHolonomy.scalarMagneticDiagonal b t

def heatSpectralRow (b v t : ℝ) (p : ℝ × Transverse) (z : SpectralPoint) : ℂ :=
  (Real.exp (-(t / 2) * landauEnergy b v z) : ℂ) *
    conj (Complex.exp ((inner ℝ p.2 z.2 : ℂ) * Complex.I) *
      UV.RootMagnetic.normalizedLandauMode |b| z.1 (p.1 + z.2 0 / b))

theorem heatSpectralRow_continuous (b v t : ℝ) (p : ℝ × Transverse) :
    Continuous (heatSpectralRow b v t p) := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  have hψ := (normalizedMode_smooth |b| n).continuous
  unfold heatSpectralRow landauEnergy UV.RootMagnetic.landauLevel
  dsimp only
  fun_prop

theorem heatSpectralRow_square (b v t : ℝ) (p : ℝ × Transverse) (z : SpectralPoint) :
    ‖heatSpectralRow b v t p z‖ ^ 2 =
      Real.exp (-t * landauEnergy b v z) *
        ‖UV.RootMagnetic.normalizedLandauMode |b| z.1 (p.1 + z.2 0 / b)‖ ^ 2 := by
  have hPhase : ‖Complex.exp ((inner ℝ p.2 z.2 : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  unfold heatSpectralRow
  rw [norm_mul, RCLike.norm_conj, norm_mul, hPhase, one_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem heat_factor (b v t : ℝ) (x : ℝ) (n : ℕ) (k : Transverse) :
    Real.exp (-t * landauEnergy b v (n, k)) *
      ‖UV.RootMagnetic.normalizedLandauMode |b| n (x + k 0 / b)‖ ^ 2 =
    Real.exp (-t * v ^ 2) *
      (Real.exp (-t * UV.RootMagnetic.landauLevel |b| n) *
        ‖UV.RootMagnetic.normalizedLandauMode |b| n (x + k 0 / b)‖ ^ 2) *
      Real.exp (-t * ‖(momentumSplit k).2‖ ^ 2) := by
  rw [momentumSplit_free_norm]
  unfold landauEnergy
  rw [show -t * (UV.RootMagnetic.landauLevel |b| n + (k 1) ^ 2 + (k 2) ^ 2 + v ^ 2) =
    (-t * v ^ 2 + -t * UV.RootMagnetic.landauLevel |b| n) +
      -t * ((k 1) ^ 2 + (k 2) ^ 2) by ring,
    Real.exp_add, Real.exp_add]
  ring

theorem heatSpectralRow_square_lintegral {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (p : ℝ × Transverse) :
    (∫⁻ z, ENNReal.ofReal (‖heatSpectralRow b v t p z‖ ^ 2) ∂spectralMeasure) =
      ENNReal.ofReal (scalarHeatDensity b v t) := by
  have hD := scalarMagneticDiagonal_nonneg hb ht
  let F : ℝ → ℝ≥0∞ := fun a => ∑' n : ℕ, ENNReal.ofReal
    (Real.exp (-t * UV.RootMagnetic.landauLevel |b| n) *
      ‖UV.RootMagnetic.normalizedLandauMode |b| n (p.1 + a / b)‖ ^ 2)
  let G : FreeMomentum → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (-t * ‖q‖ ^ 2))
  have hF : Measurable F := by
    apply Measurable.ennreal_tsum
    intro n
    have hψ := (normalizedMode_smooth |b| n).continuous
    fun_prop
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal (‖heatSpectralRow b v t p z‖ ^ 2))
      spectralMeasure := ((heatSpectralRow_continuous b v t p).norm.pow 2).measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_prod_symm _ hmeas]
  simp_rw [lintegral_count, heatSpectralRow_square]
  have hsum (k : Transverse) :
      (∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-t * landauEnergy b v (n, k)) *
          ‖UV.RootMagnetic.normalizedLandauMode |b| n (p.1 + k 0 / b)‖ ^ 2)) =
        ENNReal.ofReal (Real.exp (-t * v ^ 2)) * (F (momentumSplit k).1 * G (momentumSplit k).2) := by
    simp_rw [heat_factor b v t p.1]
    simp_rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))),
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    simp only [F, G, momentumSplit_apply, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ring
  simp_rw [hsum]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    physical_momentum_lintegral_factor F G hF.aemeasurable hG.aemeasurable]
  change ENNReal.ofReal (Real.exp (-t * v ^ 2)) *
    ((∫⁻ a, F a ∂physicalMomentumMeasure ℝ) *
      ∫⁻ q, G q ∂physicalMomentumMeasure FreeMomentum) = _
  rw [show (∫⁻ a, F a ∂physicalMomentumMeasure ℝ) =
      ENNReal.ofReal (4 * Real.pi * t * UV.ContinueNormalHolonomy.scalarMagneticDiagonal b t)
      from physical_landau_sum_lintegral hb ht p.1,
    show (∫⁻ q, G q ∂physicalMomentumMeasure FreeMomentum) =
      ENNReal.ofReal (1 / (4 * Real.pi * t))
      from physical_free_two_gaussian_lintegral ht,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  unfold scalarHeatDensity
  field_simp [Real.pi_ne_zero, ht.ne']

theorem heatSpectralRow_memLp {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (p : ℝ × Transverse) :
    MemLp (heatSpectralRow b v t p) 2 spectralMeasure := by
  have hm := (heatSpectralRow_continuous b v t p).aestronglyMeasurable (μ := spectralMeasure)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _)),
    heatSpectralRow_square_lintegral hb ht]
  exact ENNReal.ofReal_lt_top

def spectralRow {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (p : ℝ × Transverse) : LandauCarrier :=
  (heatSpectralRow_memLp hb ht v p).toLp (heatSpectralRow b v t p)

theorem spectralRow_ae {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (p : ℝ × Transverse) :
    ⇑(spectralRow hb ht v p) =ᵐ[spectralMeasure] heatSpectralRow b v t p :=
  (heatSpectralRow_memLp hb ht v p).coeFn_toLp

theorem spectralRow_norm_square {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (p : ℝ × Transverse) :
    ‖spectralRow hb ht v p‖ ^ 2 = scalarHeatDensity b v t := by
  have hnorm : ENNReal.ofReal (‖spectralRow hb ht v p‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖heatSpectralRow b v t p z‖ ^ 2) ∂spectralMeasure := by
    have hsq := (UV.RootMagneticProductL2.integral_square_norm (spectralRow hb ht v p)).symm
    rw [hsq, integral_congr_ae ((spectralRow_ae hb ht v p).mono
      (fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h))]
    exact ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm
        (heatSpectralRow_continuous b v t p).aestronglyMeasurable).mp
          (heatSpectralRow_memLp hb ht v p))
      (Eventually.of_forall (fun _ => sq_nonneg _))
  rw [heatSpectralRow_square_lintegral hb ht] at hnorm
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (mul_nonneg (Real.exp_nonneg _) (scalarMagneticDiagonal_nonneg hb ht))).mp hnorm

def spatialRow {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (p : ℝ × Transverse) : SpatialCarrier :=
  (landauTransform hb).symm (spectralRow hb ht v p)

theorem spatialRow_norm_square {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (p : ℝ × Transverse) :
    ‖spatialRow hb ht v p‖ ^ 2 = scalarHeatDensity b v t := by
  rw [spatialRow, LinearIsometryEquiv.norm_map, spectralRow_norm_square hb ht]

end UV.RootMagneticHeatRows

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the magnetic heat-row audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticHeatRows.heatSpectralRow_continuous,
    `UV.RootMagneticHeatRows.heatSpectralRow_square,
    `UV.RootMagneticHeatRows.heatSpectralRow_square_lintegral,
    `UV.RootMagneticHeatRows.heatSpectralRow_memLp,
    `UV.RootMagneticHeatRows.spectralRow_ae,
    `UV.RootMagneticHeatRows.spectralRow_norm_square,
    `UV.RootMagneticHeatRows.spatialRow_norm_square
  ]
  for name in roots do
    unless env.contains name do throwError "Missing magnetic heat-row theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticHeatRows).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticHeatRows"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved magnetic heat-row axiom {name}"
  Lean.logInfo m!"Magnetic heat-row public roots: {roots.size}"
  Lean.logInfo m!"Magnetic heat-row compiled declarations: {names.length}"
  Lean.logInfo m!"Magnetic heat-row transitive axioms: {state.axioms.toList}"
