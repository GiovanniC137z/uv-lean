import UV.CompletionRootMagneticPhysicalFourier
import UV.CompletionRootMagneticLandauTransform
import UV.ContinueGaugeRootTrace

/-! Exact decomposition of the physical three-dimensional momentum
measure into the magnetic degeneracy coordinate and the two free
coordinates. The Jacobian retains every factor of 2π. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal InnerProductSpace
open UV.RootMagneticPhysicalFourier UV.RootMagneticLandauTransform

namespace UV.RootMagneticMomentumSplit

abbrev FreeMomentum := EuclideanSpace ℝ (Fin 2)

def momentumSplit : Transverse ≃ᵐ ℝ × FreeMomentum :=
  (EuclideanSpace.measurableEquiv (Fin 3)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin 2)).symm))

theorem momentumSplit_apply (k : Transverse) :
    momentumSplit k = (k 0, WithLp.toLp 2 (fun j : Fin 2 => k j.succ)) := rfl

theorem momentumSplit_volume :
    MeasurePreserving momentumSplit (volume : Measure Transverse)
      ((volume : Measure ℝ).prod (volume : Measure FreeMomentum)) := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
        (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)))
  simpa only [Measure.volume_eq_prod] using h

theorem momentumSplit_physical :
    MeasurePreserving momentumSplit (physicalMomentumMeasure Transverse)
      ((physicalMomentumMeasure ℝ).prod (physicalMomentumMeasure FreeMomentum)) := by
  refine ⟨momentumSplit.measurable, ?_⟩
  simp only [physicalMomentumMeasure, scaledMomentumMeasure,
    finrank_euclideanSpace, Module.finrank_self, pow_one, Fintype.card_fin]
  rw [Measure.map_smul, momentumSplit_volume.map_eq,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [Real.pi_ne_zero]

theorem momentumSplit_free_norm (k : Transverse) :
    ‖(momentumSplit k).2‖ ^ 2 = (k 1) ^ 2 + (k 2) ^ 2 := by
  rw [momentumSplit_apply, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  rfl

theorem physical_momentum_lintegral_factor (F : ℝ → ℝ≥0∞)
    (G : FreeMomentum → ℝ≥0∞) (hF : AEMeasurable F (physicalMomentumMeasure ℝ))
    (hG : AEMeasurable G (physicalMomentumMeasure FreeMomentum)) :
    (∫⁻ k : Transverse, F (momentumSplit k).1 * G (momentumSplit k).2
      ∂physicalMomentumMeasure Transverse) =
        (∫⁻ a : ℝ, F a ∂physicalMomentumMeasure ℝ) *
          ∫⁻ q : FreeMomentum, G q ∂physicalMomentumMeasure FreeMomentum := by
  rw [momentumSplit_physical.lintegral_comp_emb momentumSplit.measurableEmbedding (fun z => F z.1 * G z.2)]
  exact lintegral_prod_mul hF hG

theorem physical_free_two_gaussian_lintegral {t : ℝ} (ht : 0 < t) :
    (∫⁻ q : FreeMomentum, ENNReal.ofReal (Real.exp (-t * ‖q‖ ^ 2))
      ∂physicalMomentumMeasure FreeMomentum) = ENNReal.ofReal (1 / (4 * Real.pi * t)) := by
  have hi : Integrable (fun q : FreeMomentum => Real.exp (-t * ‖q‖ ^ 2))
      (physicalMomentumMeasure FreeMomentum) := by
    by_contra hn
    have he := physical_free_two_gaussian_integral ht
    rw [integral_undef hn] at he
    exact (one_div_pos.mpr (by positivity : 0 < 4 * Real.pi * t)).ne' he.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => Real.exp_nonneg _)), physical_free_two_gaussian_integral ht]

/-- The old concrete fibre identity uses da/(2π) inside its real
integrand. This equality transfers that normalization into the actual
physical one-dimensional momentum measure before the free directions
are multiplied in. -/
theorem physical_landau_sum_lintegral {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (x : ℝ) :
    (∫⁻ a : ℝ, ∑' n : ℕ, ENNReal.ofReal
      (Real.exp (-t * UV.RootMagnetic.landauLevel |b| n) *
        ‖UV.RootMagnetic.normalizedLandauMode |b| n (x + a / b)‖ ^ 2)
      ∂physicalMomentumMeasure ℝ) =
        ENNReal.ofReal (4 * Real.pi * t * UV.ContinueNormalHolonomy.scalarMagneticDiagonal b t) := by
  rw [physicalMomentumMeasure, scaledMomentumMeasure]
  simp only [Module.finrank_self, pow_one, lintegral_smul_measure, smul_eq_mul]
  have he : ENNReal.ofReal ((2 * Real.pi)⁻¹) *
      (∫⁻ a : ℝ, ∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-t * UV.RootMagnetic.landauLevel |b| n) *
          ‖UV.RootMagnetic.normalizedLandauMode |b| n (x + a / b)‖ ^ 2)) =
      ∫⁻ a : ℝ, ∑' n : ℕ, ENNReal.ofReal (UV.RootMagnetic.landauFibreDiagonal b t x n a) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro a
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold UV.RootMagnetic.landauFibreDiagonal
    rw [show -t * UV.RootMagnetic.landauLevel |b| n =
      -(UV.RootMagnetic.landauLevel |b| n * t) by ring]
    ring
  rw [he]
  exact UV.RootMagnetic.normalized_landau_fibre_heat hb ht x

theorem scalarMagneticDiagonal_nonneg {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) :
    0 ≤ UV.ContinueNormalHolonomy.scalarMagneticDiagonal b t := by
  rw [UV.ContinueNormalHolonomy.scalarMagneticDiagonal_landau hb ht]
  exact div_nonneg
    (mul_nonneg (div_nonneg (abs_nonneg b) (by positivity))
      (tsum_nonneg (fun _ => Real.exp_nonneg _))) (by positivity)

end UV.RootMagneticMomentumSplit

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the magnetic physical momentum split audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticMomentumSplit.momentumSplit_apply,
    `UV.RootMagneticMomentumSplit.momentumSplit_volume,
    `UV.RootMagneticMomentumSplit.momentumSplit_physical,
    `UV.RootMagneticMomentumSplit.momentumSplit_free_norm,
    `UV.RootMagneticMomentumSplit.physical_momentum_lintegral_factor,
    `UV.RootMagneticMomentumSplit.physical_free_two_gaussian_lintegral,
    `UV.RootMagneticMomentumSplit.physical_landau_sum_lintegral,
    `UV.RootMagneticMomentumSplit.scalarMagneticDiagonal_nonneg
  ]
  for name in roots do
    unless env.contains name do throwError "Missing magnetic physical momentum split theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticMomentumSplit).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticMomentumSplit"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved magnetic physical momentum split axiom {name}"
  Lean.logInfo m!"Magnetic physical momentum split public roots: {roots.size}"
  Lean.logInfo m!"Magnetic physical momentum split compiled declarations: {names.length}"
  Lean.logInfo m!"Magnetic physical momentum split transitive axioms: {state.axioms.toList}"
