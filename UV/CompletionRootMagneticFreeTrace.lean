import UV.CompletionRootMagneticFreeHeat
import UV.CompletionRootMagneticTraceFromRows

/-! Exact zero-field local heat trace of the actual free differential
operator. The full four-dimensional Gaussian is the squared norm of a
constructed half-time row of the same Fourier heat semigroup. Dense
literal inverse tests identify its output representative before the
local trace is taken.
-/

noncomputable section
open scoped NNReal
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
open UV.RootMagneticPhysicalFourier UV.RootMagneticInverseFourier
open UV.RootMagneticFreeGraph UV.RootMagneticFreeHeat
open UV.RootMagneticHeatRepresentation UV.RootMagneticLocalTrace
open UV.RootMagneticTraceFromRows

namespace UV.RootMagneticFreeTrace

def freeHeatDensity (v t : ℝ) : ℝ := Real.exp (-t * v ^ 2) / (4 * Real.pi * t) ^ 2

def freeSpectralRow (v t : ℝ) (x k : FourSpace) : ℂ :=
  (Real.exp (-(t / 2) * freeEnergy v k) : ℂ) *
    conj (Complex.exp ((inner ℝ x k : ℂ) * Complex.I))

theorem freeSpectralRow_continuous (v t : ℝ) (x : FourSpace) :
    Continuous (freeSpectralRow v t x) := by
  unfold freeSpectralRow freeEnergy
  fun_prop

theorem freeSpectralRow_square (v t : ℝ) (x k : FourSpace) :
    ‖freeSpectralRow v t x k‖ ^ 2 = Real.exp (-t * freeEnergy v k) := by
  have hphase : ‖Complex.exp ((inner ℝ x k : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  unfold freeSpectralRow
  rw [norm_mul, RCLike.norm_conj, hphase, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem physical_free_four_gaussian_lintegral {t : ℝ} (ht : 0 < t) :
    (∫⁻ k : FourSpace, ENNReal.ofReal (Real.exp (-t * ‖k‖ ^ 2))
      ∂physicalMomentumMeasure FourSpace) = ENNReal.ofReal (1 / (4 * Real.pi * t) ^ 2) := by
  have hi : Integrable (fun k : FourSpace => Real.exp (-t * ‖k‖ ^ 2))
      (physicalMomentumMeasure FourSpace) := by
    by_contra hn
    have he := physical_free_four_gaussian_integral ht
    rw [integral_undef hn] at he
    exact (one_div_pos.mpr (by positivity : 0 < (4 * Real.pi * t) ^ 2)).ne' he.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => Real.exp_nonneg _)), physical_free_four_gaussian_integral ht]

theorem freeSpectralRow_square_lintegral {t : ℝ} (ht : 0 < t) (v : ℝ) (x : FourSpace) :
    (∫⁻ k, ENNReal.ofReal (‖freeSpectralRow v t x k‖ ^ 2)
      ∂physicalMomentumMeasure FourSpace) = ENNReal.ofReal (freeHeatDensity v t) := by
  simp_rw [freeSpectralRow_square]
  have he (k : FourSpace) : Real.exp (-t * freeEnergy v k) =
      Real.exp (-t * v ^ 2) * Real.exp (-t * ‖k‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    unfold freeEnergy
    ring
  simp_rw [he, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    physical_free_four_gaussian_lintegral ht, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  unfold freeHeatDensity
  ring

theorem freeSpectralRow_memLp {t : ℝ} (ht : 0 < t) (v : ℝ) (x : FourSpace) :
    MemLp (freeSpectralRow v t x) 2 (physicalMomentumMeasure FourSpace) := by
  have hm := (freeSpectralRow_continuous v t x).aestronglyMeasurable (μ := physicalMomentumMeasure FourSpace)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _)),
    freeSpectralRow_square_lintegral ht]
  exact ENNReal.ofReal_lt_top

def freeRow {t : ℝ} (ht : 0 < t) (v : ℝ) (x : FourSpace) : FreeMomentumCarrier :=
  (freeSpectralRow_memLp ht v x).toLp (freeSpectralRow v t x)

theorem freeRow_ae {t : ℝ} (ht : 0 < t) (v : ℝ) (x : FourSpace) :
    ⇑(freeRow ht v x) =ᵐ[physicalMomentumMeasure FourSpace] freeSpectralRow v t x :=
  (freeSpectralRow_memLp ht v x).coeFn_toLp

theorem freeRow_norm_square {t : ℝ} (ht : 0 < t) (v : ℝ) (x : FourSpace) :
    ‖freeRow ht v x‖ ^ 2 = freeHeatDensity v t := by
  have he : ENNReal.ofReal (‖freeRow ht v x‖ ^ 2) =
      ∫⁻ k, ENNReal.ofReal (‖freeSpectralRow v t x k‖ ^ 2)
        ∂physicalMomentumMeasure FourSpace := by
    rw [← UV.RootMagneticProductL2.integral_square_norm]
    rw [integral_congr_ae ((freeRow_ae ht v x).mono
      (fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h))]
    exact ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm
        (freeSpectralRow_continuous v t x).aestronglyMeasurable).mp (freeSpectralRow_memLp ht v x))
      (Eventually.of_forall (fun _ => sq_nonneg _))
  rw [freeSpectralRow_square_lintegral ht] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by unfold freeHeatDensity; positivity)).mp he

def freeSpatialRow {t : ℝ} (ht : 0 < t) (v : ℝ) (x : FourSpace) : FreeCarrier :=
  physicalFourier.symm (freeRow ht v x)

theorem freeSpatialRow_norm_square {t : ℝ} (ht : 0 < t) (v : ℝ) (x : FourSpace) :
    ‖freeSpatialRow ht v x‖ ^ 2 = freeHeatDensity v t := by
  rw [freeSpatialRow, LinearIsometryEquiv.norm_map, freeRow_norm_square ht]

private theorem freeSpatialRow_inner_core {t : ℝ} (ht : 0 < t) (v : ℝ)
    (x : FourSpace) (f : FreeAmplitude) :
    ⟪freeSpatialRow ht v x, freeLiteralCoreVector f⟫_ℂ =
      physicalInverseFourierIntegral (freeHeatAmplitude v (t / 2) f).val x := by
  rw [freeSpatialRow, freeLiteralCoreVector, inverseCompactSchwartz_toLp,
    LinearIsometryEquiv.inner_map_map, L2.inner_def, physicalInverseFourierIntegral]
  apply integral_congr_ae
  filter_upwards [freeRow_ae ht v x, f.val.coeFn_toLp 2 (physicalMomentumMeasure FourSpace)]
    with k hr hf
  rw [hr, hf, RCLike.inner_apply, freeHeatAmplitude_apply]
  have hc (w : ℂ) : conj (conj w) = w := star_star w
  rw [freeSpectralRow, map_mul, Complex.conj_ofReal, hc]
  ring

private theorem freeHeat_core_row_ae {t : ℝ} (ht : 0 < t) (v : ℝ) (f : FreeAmplitude) :
    ⇑(freeHeat v (halfTime ht) (freeLiteralCoreVector f)) =ᵐ[volume]
      fun x => ⟪freeSpatialRow ht v x, freeLiteralCoreVector f⟫_ℂ := by
  rw [freeHeat_core, freeLiteralCoreVector, inverseCompactSchwartz_toLp]
  filter_upwards [physicalFourier_symm_compact_ae (freeHeatAmplitude v (t / 2) f).val
    (freeHeatAmplitude v (t / 2) f).property] with x hx
  exact hx.trans (freeSpatialRow_inner_core ht v x f).symm

theorem freeHeat_half_row_ae {t : ℝ} (ht : 0 < t) (v : ℝ) (f : FreeCarrier) :
    ⇑(freeHeat v (halfTime ht) f) =ᵐ[volume] fun x => ⟪freeSpatialRow ht v x, f⟫_ℂ := by
  obtain ⟨c, hc, hlim⟩ := mem_closure_iff_seq_limit.mp (freeLiteralCoreVector_dense f)
  have hHeat := ((freeHeat v (halfTime ht)).continuous.tendsto f).comp hlim
  obtain ⟨s, hs, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hHeat).exists_seq_tendsto_ae
  have hRep : ∀ᵐ x ∂(volume : Measure FourSpace), ∀ n : ℕ,
      freeHeat v (halfTime ht) (c (s n)) x = ⟪freeSpatialRow ht v x, c (s n)⟫_ℂ := by
    apply ae_all_iff.mpr
    intro n
    obtain ⟨φ, hφ⟩ := hc (s n)
    rw [← hφ]
    exact freeHeat_core_row_ae ht v φ
  filter_upwards [hAE, hRep] with x hx hrep
  have hp := ((innerSL ℂ (freeSpatialRow ht v x)).continuous.tendsto f).comp
    (hlim.comp hs.tendsto_atTop)
  exact tendsto_nhds_unique hx (hp.congr (fun n => (hrep n).symm))

def freeLocalizedHeat {t : ℝ} (ht : 0 < t) (v : ℝ)
    (S : Set FourSpace) (hS : MeasurableSet S) : FreeCarrier →L[ℂ] FreeCarrier :=
  (localProjection volume S hS).comp ((freeHeat v ⟨t, ht.le⟩).comp (localProjection volume S hS))

theorem free_local_heat_trace {ι : Type*} (B : HilbertBasis ι ℂ FreeCarrier)
    {t : ℝ} (ht : 0 < t) (v : ℝ) (S : Set FourSpace)
    (hS : MeasurableSet S) (hfin : volume S ≠ ∞) :
    Summable (fun i => (⟪freeLocalizedHeat ht v S hS (B i), B i⟫_ℂ).re) ∧
      (∑' i, (⟪freeLocalizedHeat ht v S hS (B i), B i⟫_ℂ).re) =
        (volume : Measure FourSpace).real S * freeHeatDensity v t := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Countable ι := separableHilbertBasis_countable B
  have htime : halfTime ht + halfTime ht = (⟨t, ht.le⟩ : ℝ≥0) := by
    apply Subtype.ext
    change t / 2 + t / 2 = t
    ring
  have hK : (freeHeat v (halfTime ht)).comp (freeHeat v (halfTime ht)) =
      freeHeat v ⟨t, ht.le⟩ := by rw [← freeHeat_add, htime]
  exact represented_local_trace volume B (freeHeat v (halfTime ht)) (freeHeat v ⟨t, ht.le⟩)
    (freeHeat_adjoint v _) hK (freeSpatialRow ht v) (freeHeatDensity v t)
    (by unfold freeHeatDensity; positivity) (freeSpatialRow_norm_square ht v)
    (freeHeat_half_row_ae ht v) S hS hfin

def freeBasisIndex : Type := ↥(Classical.choose (exists_hilbertBasis ℂ FreeCarrier))

def freeBasis : HilbertBasis freeBasisIndex ℂ FreeCarrier :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ FreeCarrier))

theorem canonical_free_local_heat_trace {t : ℝ} (ht : 0 < t) (v : ℝ)
    (S : Set FourSpace) (hS : MeasurableSet S) (hfin : volume S ≠ ∞) :
    Summable (fun i => (⟪freeLocalizedHeat ht v S hS (freeBasis i), freeBasis i⟫_ℂ).re) ∧
      (∑' i, (⟪freeLocalizedHeat ht v S hS (freeBasis i), freeBasis i⟫_ℂ).re) =
        (volume : Measure FourSpace).real S * freeHeatDensity v t :=
  free_local_heat_trace freeBasis ht v S hS hfin

end UV.RootMagneticFreeTrace

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the actual free local heat-trace audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticFreeTrace.freeSpectralRow_continuous,
    `UV.RootMagneticFreeTrace.freeSpectralRow_square,
    `UV.RootMagneticFreeTrace.freeSpectralRow_square_lintegral,
    `UV.RootMagneticFreeTrace.freeSpectralRow_memLp,
    `UV.RootMagneticFreeTrace.freeRow_ae,
    `UV.RootMagneticFreeTrace.freeRow_norm_square,
    `UV.RootMagneticFreeTrace.freeSpatialRow_norm_square,
    `UV.RootMagneticFreeTrace.freeHeat_half_row_ae,
    `UV.RootMagneticFreeTrace.free_local_heat_trace,
    `UV.RootMagneticFreeTrace.canonical_free_local_heat_trace
  ]
  for name in roots do
    unless env.contains name do throwError "Missing actual free local heat-trace theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticFreeTrace).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticFreeTrace"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved actual free local heat-trace axiom {name}"
  Lean.logInfo m!"Actual free local heat-trace public roots: {roots.size}"
  Lean.logInfo m!"Actual free local heat-trace compiled declarations: {names.length}"
  Lean.logInfo m!"Actual free local heat-trace transitive axioms: {state.axioms.toList}"
