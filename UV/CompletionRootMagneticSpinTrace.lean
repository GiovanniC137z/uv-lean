import UV.CompletionRootMagneticFiniteBlocks
import UV.CompletionRootMagneticFreeTrace
import UV.ContinueGaugeRootSpin

/-! The five-component Cartan spin operator acting on actual spatial
L² fields. Its local trace is obtained from a complete product Hilbert
basis and the proved scalar heat trace. Both shifted polarizations and
all three unshifted components are retained.
-/

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open UV.RootMagnetic UV.RootMagneticLandauTransform
open UV.RootMagneticHeatSemigroup UV.RootMagneticHeatRepresentation
open UV.RootMagneticHeatRows UV.RootMagneticLocalTrace
open UV.RootMagneticFreeGraph UV.RootMagneticFreeHeat UV.RootMagneticFreeTrace
open UV.RootMagneticFiniteBlocks

namespace UV.RootMagneticSpinTrace

def spinHeatMatrix (b t : ℝ) : Matrix RootPolarization RootPolarization ℂ :=
  NormedSpace.exp ℂ (-(t : ℂ) • rootCartanSpin b)

def spinTrace (b t : ℝ) : ℝ :=
  Real.exp (-2 * b * t) + Real.exp (2 * b * t) + 3

theorem rootCartanSpin_hermitian (b : ℝ) : (rootCartanSpin b).IsHermitian := by
  have hd : (Matrix.diagonal (rootSpinShifts b)).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    rcases i with i | i
    · fin_cases i <;> simp [rootSpinShifts, IsSelfAdjoint]
    · simp [rootSpinShifts, IsSelfAdjoint]
  have he : rootCircularBasis * Matrix.diagonal (rootSpinShifts b) *
      rootCircularBasis.conjTranspose = rootCartanSpin b := by
    rw [← rootCartanSpin_eigenframe, Matrix.mul_assoc, rootCircularBasis_unitary.2, mul_one]
  rw [← he]
  exact Matrix.isHermitian_mul_mul_conjTranspose rootCircularBasis hd

theorem spinHeatMatrix_hermitian (b t : ℝ) : (spinHeatMatrix b t).IsHermitian := by
  apply Matrix.IsHermitian.exp
  change (-(t : ℂ) • rootCartanSpin b).conjTranspose = _
  rw [Matrix.conjTranspose_smul, (rootCartanSpin_hermitian b).eq]
  simp

theorem spinHeatMatrix_zero (b : ℝ) : spinHeatMatrix b 0 = 1 := by
  simp [spinHeatMatrix]

theorem spinHeatMatrix_add (b s t : ℝ) :
    spinHeatMatrix b (s + t) = spinHeatMatrix b s * spinHeatMatrix b t := by
  have hc : Commute (-(s : ℂ) • rootCartanSpin b) (-(t : ℂ) • rootCartanSpin b) :=
    ((Commute.refl (rootCartanSpin b)).smul_left (-(s : ℂ))).smul_right (-(t : ℂ))
  unfold spinHeatMatrix
  rw [Complex.ofReal_add, neg_add, add_smul, Matrix.exp_add_of_commute ℂ _ _ hc]

theorem spinHeatMatrix_trace (b t : ℝ) :
    (Matrix.trace (spinHeatMatrix b t)).re = spinTrace b t := by
  rw [spinHeatMatrix, rootCartanSpin_heat_trace]
  have hm : -2 * (b : ℂ) * t = ((-2 * b * t : ℝ) : ℂ) := by push_cast; ring
  have hp : 2 * (b : ℂ) * t = ((2 * b * t : ℝ) : ℂ) := by push_cast; ring
  rw [hm, hp, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  simp only [spinTrace, Complex.add_re, Complex.ofReal_re]
  norm_num

theorem spinTrace_neg (b t : ℝ) : spinTrace (-b) t = spinTrace b t := by
  unfold spinTrace
  rw [show -2 * -b * t = 2 * b * t by ring,
    show 2 * -b * t = -2 * b * t by ring]
  ring

theorem spinTrace_abs (b t : ℝ) : spinTrace |b| t = spinTrace b t := by
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb]
  · rw [abs_of_neg hb, spinTrace_neg]

theorem spinTrace_statistics (b t : ℝ) :
    2 * (spinTrace b t / 2 - 1) = rootSpinGhostTrace (b * t) := by
  unfold spinTrace rootSpinGhostTrace
  rw [show -(2 * (b * t)) = -2 * b * t by ring]
  ring

def vectorHeat {b : ℝ} (hb : b ≠ 0) (v : ℝ) (t : ℝ≥0) :
    FiniteCarrier RootPolarization SpatialCarrier →L[ℂ]
      FiniteCarrier RootPolarization SpatialCarrier :=
  blockOperator (spinHeatMatrix b t) (spatialHeat hb v t)

theorem vectorHeat_zero {b : ℝ} (hb : b ≠ 0) (v : ℝ) :
    vectorHeat hb v 0 = ContinuousLinearMap.id ℂ _ := by
  rw [vectorHeat, NNReal.coe_zero, spinHeatMatrix_zero, spatialHeat_zero, blockOperator_one_id]

theorem vectorHeat_add {b : ℝ} (hb : b ≠ 0) (v : ℝ) (s t : ℝ≥0) :
    vectorHeat hb v (s + t) = (vectorHeat hb v s).comp (vectorHeat hb v t) := by
  rw [vectorHeat, NNReal.coe_add, spinHeatMatrix_add, spatialHeat_add,
    ← blockOperator_comp]
  rfl

set_option maxHeartbeats 1200000 in
theorem vectorHeat_adjoint {b : ℝ} (hb : b ≠ 0) (v : ℝ) (t : ℝ≥0) :
    (vectorHeat hb v t).adjoint = vectorHeat hb v t := by
  rw [vectorHeat, blockOperator_adjoint, (spinHeatMatrix_hermitian b t).eq,
    spatialHeat_adjoint]

def vectorLocalizedHeat {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) :
    FiniteCarrier RootPolarization SpatialCarrier →L[ℂ]
      FiniteCarrier RootPolarization SpatialCarrier :=
  blockOperator (spinHeatMatrix b t) (localizedHeat hb ht v S hS)

theorem vectorLocalizedHeat_is_localization {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) :
    let P := blockOperator (1 : Matrix RootPolarization RootPolarization ℂ)
      (localProjection spatialMeasure S hS)
    vectorLocalizedHeat hb ht v S hS =
      P.comp ((vectorHeat hb v ⟨t, ht.le⟩).comp P) := by
  dsimp only
  rw [vectorHeat, blockOperator_comp, blockOperator_comp, one_mul, mul_one]
  rfl

theorem vector_local_heat_trace {ι : Type*} (B : HilbertBasis ι ℂ SpatialCarrier)
    {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) (hfin : spatialMeasure S ≠ ∞) :
    Summable (fun p : RootPolarization × ι =>
      (⟪vectorLocalizedHeat hb ht v S hS (blockBasis B p), blockBasis B p⟫_ℂ).re) ∧
      (∑' p : RootPolarization × ι,
        (⟪vectorLocalizedHeat hb ht v S hS (blockBasis B p), blockBasis B p⟫_ℂ).re) =
        spatialMeasure.real S * (scalarHeatDensity b v t * spinTrace b t) := by
  have hscalar := magnetic_local_heat_trace_all_bases B hb ht v S hS hfin
  have hreal (j : ι) : (⟪localizedHeat hb ht v S hS (B j), B j⟫_ℂ).im = 0 := by
    rw [localizedHeat_factor]
    exact factor_diagonal_real _ _
  obtain ⟨hs, he⟩ := block_trace B (spinHeatMatrix b t)
    (localizedHeat hb ht v S hS) hreal hscalar.1
  refine ⟨hs, ?_⟩
  change (∑' p : RootPolarization × ι,
    (⟪blockOperator (spinHeatMatrix b t) (localizedHeat hb ht v S hS)
      (blockBasis B p), blockBasis B p⟫_ℂ).re) = _
  rw [he, spinHeatMatrix_trace, hscalar.2]
  ring

def vectorLocalizedHalf {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) :
    FiniteCarrier RootPolarization SpatialCarrier →L[ℂ]
      FiniteCarrier RootPolarization SpatialCarrier :=
  blockOperator (spinHeatMatrix b (t / 2)) (localizedHalf hb ht v S hS)

set_option maxHeartbeats 1200000 in
theorem vectorLocalizedHeat_factor {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) :
    vectorLocalizedHeat hb ht v S hS =
      (vectorLocalizedHalf hb ht v S hS).comp (vectorLocalizedHalf hb ht v S hS).adjoint := by
  rw [vectorLocalizedHalf, blockOperator_adjoint,
    (spinHeatMatrix_hermitian b (t / 2)).eq, blockOperator_comp,
    ← spinHeatMatrix_add, show t / 2 + t / 2 = t by ring, ← localizedHeat_factor]
  rfl

theorem vector_local_heat_trace_all_bases {ι : Type*}
    (B : HilbertBasis ι ℂ (FiniteCarrier RootPolarization SpatialCarrier))
    {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) (hfin : spatialMeasure S ≠ ∞) :
    Summable (fun i => (⟪vectorLocalizedHeat hb ht v S hS (B i), B i⟫_ℂ).re) ∧
      (∑' i, (⟪vectorLocalizedHeat hb ht v S hS (B i), B i⟫_ℂ).re) =
        spatialMeasure.real S * (scalarHeatDensity b v t * spinTrace b t) := by
  have h0 := vector_local_heat_trace spatialBasis hb ht v S hS hfin
  have hf := vectorLocalizedHeat_factor hb ht v S hS
  have h := factor_trace_all_bases (vectorLocalizedHalf hb ht v S hS)
    (blockBasis spatialBasis) B (by simpa only [← hf] using h0.1)
  refine ⟨by simpa only [← hf] using h.1, ?_⟩
  calc
    _ = ∑' p : RootPolarization × spatialBasisIndex,
        (⟪vectorLocalizedHeat hb ht v S hS (blockBasis spatialBasis p),
          blockBasis spatialBasis p⟫_ℂ).re := by simpa only [← hf] using h.2
    _ = _ := h0.2

theorem scalarHeatDensity_neg {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ) :
    scalarHeatDensity (-b) v t = scalarHeatDensity b v t := by
  unfold scalarHeatDensity
  rw [UV.ContinueNormalHolonomy.scalarMagneticDiagonal_landau (neg_ne_zero.mpr hb) ht,
    UV.ContinueNormalHolonomy.scalarMagneticDiagonal_landau hb ht, abs_neg]

def freeVectorLocalizedHeat {t : ℝ} (ht : 0 < t) (v : ℝ)
    (S : Set FourSpace) (hS : MeasurableSet S) :
    FiniteCarrier RootPolarization FreeCarrier →L[ℂ] FiniteCarrier RootPolarization FreeCarrier :=
  blockOperator (1 : Matrix RootPolarization RootPolarization ℂ) (freeLocalizedHeat ht v S hS)

private theorem freeLocalizedHeat_factor {t : ℝ} (ht : 0 < t) (v : ℝ)
    (S : Set FourSpace) (hS : MeasurableSet S) :
    let A := (localProjection volume S hS).comp (freeHeat v (halfTime ht))
    freeLocalizedHeat ht v S hS = A.comp A.adjoint := by
  have htime : halfTime ht + halfTime ht = (⟨t, ht.le⟩ : ℝ≥0) := by
    apply Subtype.ext
    change t / 2 + t / 2 = t
    ring
  dsimp only
  rw [ContinuousLinearMap.adjoint_comp, freeHeat_adjoint, localProjection_adjoint]
  ext1 f
  change localProjection volume S hS
    (freeHeat v ⟨t, ht.le⟩ (localProjection volume S hS f)) =
      localProjection volume S hS
        (freeHeat v (halfTime ht) (freeHeat v (halfTime ht) (localProjection volume S hS f)))
  exact congrArg (localProjection volume S hS)
    (congrArg (fun H : FreeCarrier →L[ℂ] FreeCarrier => H (localProjection volume S hS f))
      ((congrArg (freeHeat v) htime.symm).trans (freeHeat_add v _ _)))

theorem free_vector_local_heat_trace {ι : Type*} (B : HilbertBasis ι ℂ FreeCarrier)
    {t : ℝ} (ht : 0 < t) (v : ℝ) (S : Set FourSpace)
    (hS : MeasurableSet S) (hfin : volume S ≠ ∞) :
    Summable (fun p : RootPolarization × ι =>
      (⟪freeVectorLocalizedHeat ht v S hS (blockBasis B p), blockBasis B p⟫_ℂ).re) ∧
      (∑' p : RootPolarization × ι,
        (⟪freeVectorLocalizedHeat ht v S hS (blockBasis B p), blockBasis B p⟫_ℂ).re) =
        (volume : Measure FourSpace).real S * (5 * freeHeatDensity v t) := by
  have hscalar := free_local_heat_trace B ht v S hS hfin
  have hreal (j : ι) : (⟪freeLocalizedHeat ht v S hS (B j), B j⟫_ℂ).im = 0 := by
    rw [freeLocalizedHeat_factor]
    exact factor_diagonal_real _ _
  obtain ⟨hs, he⟩ := block_trace B (1 : Matrix RootPolarization RootPolarization ℂ)
    (freeLocalizedHeat ht v S hS) hreal hscalar.1
  refine ⟨hs, ?_⟩
  change (∑' p : RootPolarization × ι,
    (⟪blockOperator (1 : Matrix RootPolarization RootPolarization ℂ)
      (freeLocalizedHeat ht v S hS) (blockBasis B p), blockBasis B p⟫_ℂ).re) = _
  rw [he, hscalar.2]
  have hfive : (Matrix.trace (1 : Matrix RootPolarization RootPolarization ℂ)).re = 5 := by
    simp [Matrix.trace, RootPolarization]
  rw [hfive]
  ring

end UV.RootMagneticSpinTrace

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the actual Cartan spin trace audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticSpinTrace.rootCartanSpin_hermitian,
    `UV.RootMagneticSpinTrace.spinHeatMatrix_hermitian,
    `UV.RootMagneticSpinTrace.spinHeatMatrix_zero,
    `UV.RootMagneticSpinTrace.spinHeatMatrix_add,
    `UV.RootMagneticSpinTrace.spinHeatMatrix_trace,
    `UV.RootMagneticSpinTrace.spinTrace_neg,
    `UV.RootMagneticSpinTrace.spinTrace_abs,
    `UV.RootMagneticSpinTrace.spinTrace_statistics,
    `UV.RootMagneticSpinTrace.vectorHeat_zero,
    `UV.RootMagneticSpinTrace.vectorHeat_add,
    `UV.RootMagneticSpinTrace.vectorHeat_adjoint,
    `UV.RootMagneticSpinTrace.vectorLocalizedHeat_is_localization,
    `UV.RootMagneticSpinTrace.vector_local_heat_trace,
    `UV.RootMagneticSpinTrace.vectorLocalizedHeat_factor,
    `UV.RootMagneticSpinTrace.vector_local_heat_trace_all_bases,
    `UV.RootMagneticSpinTrace.scalarHeatDensity_neg,
    `UV.RootMagneticSpinTrace.free_vector_local_heat_trace
  ]
  for name in roots do
    unless env.contains name do throwError "Missing actual Cartan spin trace theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticSpinTrace).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticSpinTrace"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved actual Cartan spin trace axiom {name}"
  Lean.logInfo m!"Actual Cartan spin trace public roots: {roots.size}"
  Lean.logInfo m!"Actual Cartan spin trace compiled declarations: {names.length}"
  Lean.logInfo m!"Actual Cartan spin trace transitive axioms: {state.axioms.toList}"
