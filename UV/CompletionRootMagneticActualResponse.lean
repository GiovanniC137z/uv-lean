import UV.CompletionRootMagneticSpinTrace

/-! Root-pair statistics and the quadratic proper-time response built
from the actual localized magnetic and free L² operators. The windows
may be any measurable finite sets of nonzero volume. Dividing their
proved local traces by their volumes gives the source heat density.
The differential identification of the vector generator is a separate
obligation from this trace and coefficient assembly.
-/

noncomputable section
open scoped ENNReal
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
open UV.RootMagnetic UV.RootMagneticLandauTransform
open UV.RootMagneticHeatRows UV.RootMagneticLocalTrace
open UV.RootMagneticFreeGraph UV.RootMagneticFreeTrace
open UV.RootMagneticFiniteBlocks UV.RootMagneticSpinTrace

namespace UV.RootMagneticActualResponse

def magneticScalarTrace {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) : ℝ :=
  ∑' j, (⟪localizedHeat hb ht v S hS (spatialBasis j), spatialBasis j⟫_ℂ).re

def magneticVectorTrace {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) : ℝ :=
  ∑' p : RootPolarization × spatialBasisIndex,
    (⟪vectorLocalizedHeat hb ht v S hS (blockBasis spatialBasis p),
      blockBasis spatialBasis p⟫_ℂ).re

def freeScalarTrace {t : ℝ} (ht : 0 < t) (v : ℝ)
    (W : Set FourSpace) (hW : MeasurableSet W) : ℝ :=
  ∑' j, (⟪freeLocalizedHeat ht v W hW (freeBasis j), freeBasis j⟫_ℂ).re

def freeVectorTrace {t : ℝ} (ht : 0 < t) (v : ℝ)
    (W : Set FourSpace) (hW : MeasurableSet W) : ℝ :=
  ∑' p : RootPolarization × freeBasisIndex,
    (⟪freeVectorLocalizedHeat ht v W hW (blockBasis freeBasis p),
      blockBasis freeBasis p⟫_ℂ).re

theorem magneticScalarTrace_value {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) (hfin : spatialMeasure S ≠ ∞) :
    magneticScalarTrace hb ht v S hS = spatialMeasure.real S * scalarHeatDensity b v t :=
  (canonical_magnetic_local_heat_trace hb ht v S hS hfin).2

theorem magneticVectorTrace_value {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) (hfin : spatialMeasure S ≠ ∞) :
    magneticVectorTrace hb ht v S hS =
      spatialMeasure.real S * (scalarHeatDensity b v t * spinTrace b t) :=
  (vector_local_heat_trace spatialBasis hb ht v S hS hfin).2

theorem freeScalarTrace_value {t : ℝ} (ht : 0 < t) (v : ℝ)
    (W : Set FourSpace) (hW : MeasurableSet W) (hfin : volume W ≠ ∞) :
    freeScalarTrace ht v W hW = (volume : Measure FourSpace).real W * freeHeatDensity v t :=
  (canonical_free_local_heat_trace ht v W hW hfin).2

theorem freeVectorTrace_value {t : ℝ} (ht : 0 < t) (v : ℝ)
    (W : Set FourSpace) (hW : MeasurableSet W) (hfin : volume W ≠ ∞) :
    freeVectorTrace ht v W hW = (volume : Measure FourSpace).real W * (5 * freeHeatDensity v t) :=
  (free_vector_local_heat_trace freeBasis ht v W hW hfin).2

/-- The actual relative trace per unit volume. At zero field the same
zero-field vector and ghost traces are subtracted from themselves.
Only positive proper times enter the source observable. -/
def actualRootPairHeat (b v t : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (W : Set FourSpace) (hW : MeasurableSet W) : ℝ :=
  if ht : 0 < t then
    let F := 2 * (freeVectorTrace ht v W hW / 2 - freeScalarTrace ht v W hW) /
      (volume : Measure FourSpace).real W
    if hb : b = 0 then F - F else
      ((magneticVectorTrace hb ht v S hS / 2 - magneticScalarTrace hb ht v S hS) +
        (magneticVectorTrace (neg_ne_zero.mpr hb) ht v S hS / 2 -
          magneticScalarTrace (neg_ne_zero.mpr hb) ht v S hS)) /
            spatialMeasure.real S - F
  else 0

private theorem density_statistics {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ) :
    scalarHeatDensity b v t * (2 * (spinTrace b t / 2 - 1)) -
      3 * freeHeatDensity v t = rootLevelHeat b t v := by
  have hspin : 2 * (spinTrace b t / 2 - 1) = rootSpinGhostTrace (|b| * t) := by
    rw [← spinTrace_abs b t, spinTrace_statistics]
  rw [hspin, scalarHeatDensity, freeHeatDensity, rootLevelHeat, if_neg hb,
    UV.ContinueNormalHolonomy.scalarMagneticDiagonal_landau hb ht]
  ring

theorem actual_root_pair_heat_density (b v : ℝ) {t : ℝ} (ht : 0 < t)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hSfin : spatialMeasure S ≠ ∞) (hSvol : spatialMeasure.real S ≠ 0)
    (W : Set FourSpace) (hW : MeasurableSet W)
    (hWfin : volume W ≠ ∞) (hWvol : (volume : Measure FourSpace).real W ≠ 0) :
    actualRootPairHeat b v t S hS W hW = rootLevelHeat b t v := by
  by_cases hb : b = 0
  · simp [actualRootPairHeat, ht, hb, rootLevelHeat]
  · rw [actualRootPairHeat, dif_pos ht, dif_neg hb]
    rw [magneticVectorTrace_value hb ht v S hS hSfin,
      magneticScalarTrace_value hb ht v S hS hSfin,
      magneticVectorTrace_value (neg_ne_zero.mpr hb) ht v S hS hSfin,
      magneticScalarTrace_value (neg_ne_zero.mpr hb) ht v S hS hSfin,
      freeVectorTrace_value ht v W hW hWfin,
      freeScalarTrace_value ht v W hW hWfin,
      scalarHeatDensity_neg hb ht, spinTrace_neg]
    rw [← density_statistics hb ht v]
    field_simp [hSvol, hWvol]
    ring

/-- Literal source heat difference after the actual scalar/vector/ghost
local traces, the two charged roots, and the zero-field subtraction have
all been assembled. -/
theorem actual_root_pair_heat_formula (b v : ℝ) {t : ℝ} (ht : 0 < t)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hSfin : spatialMeasure S ≠ ∞) (hSvol : spatialMeasure.real S ≠ 0)
    (W : Set FourSpace) (hW : MeasurableSet W)
    (hWfin : volume W ≠ ∞) (hWvol : (volume : Measure FourSpace).real W ≠ 0) :
    actualRootPairHeat b v t S hS W hW =
      Real.exp (-t * v ^ 2) / (4 * Real.pi * t) ^ 2 * heatBracket (b * t) := by
  rw [actual_root_pair_heat_density b v ht S hS hSfin hSvol W hW hWfin hWvol,
    root_landau_heat_difference b v ht]

/-- The exact B² response of the proper-time observable formed from the
constructed localized operators. This is a limit of the actual trace
expression; no assumed trace-density transfer occurs in the statement. -/
theorem actual_root_action_response (v : ℝ) {ε T : ℝ} (hε : 0 < ε) (hT : ε < T)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hSfin : spatialMeasure S ≠ ∞) (hSvol : spatialMeasure.real S ≠ 0)
    (W : Set FourSpace) (hW : MeasurableSet W)
    (hWfin : volume W ≠ ∞) (hWvol : (volume : Measure FourSpace).real W ≠ 0) :
    Tendsto (fun b => (∫ t in Ioc ε T, -actualRootPairHeat b v t S hS W hW / t) / b ^ 2)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (-(7 / (2 * (4 * Real.pi) ^ 2)) * ∫ t in Ioc ε T, Real.exp (-t * v ^ 2) / t)) := by
  apply (root_level_action_response v hε hT).congr
  intro b
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change -rootLevelHeat b t v / t = -actualRootPairHeat b v t S hS W hW / t
  rw [actual_root_pair_heat_density b v (hε.trans ht.1)
    S hS hSfin hSvol W hW hWfin hWvol]

end UV.RootMagneticActualResponse

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the actual root-pair response audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticActualResponse.magneticScalarTrace_value,
    `UV.RootMagneticActualResponse.magneticVectorTrace_value,
    `UV.RootMagneticActualResponse.freeScalarTrace_value,
    `UV.RootMagneticActualResponse.freeVectorTrace_value,
    `UV.RootMagneticActualResponse.actual_root_pair_heat_density,
    `UV.RootMagneticActualResponse.actual_root_pair_heat_formula,
    `UV.RootMagneticActualResponse.actual_root_action_response
  ]
  for name in roots do
    unless env.contains name do throwError "Missing actual root-pair response theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticActualResponse).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticActualResponse"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved actual root-pair response axiom {name}"
  Lean.logInfo m!"Actual root-pair response public roots: {roots.size}"
  Lean.logInfo m!"Actual root-pair response compiled declarations: {names.length}"
  Lean.logInfo m!"Actual root-pair response transitive axioms: {state.axioms.toList}"
