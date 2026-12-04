import UV.CompletionRoughCurvatureAEMeasurable
import Lean.Util.CollectAxioms

/-! Candidate source bridge: measurable angular L²-valued profiles
have measurable Fourier coefficient readouts. The historical compiled
rough-curvature closure already proves the bound for those readouts. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal InnerProductSpace
open UV.RoughCurvature UV.RoughCurvatureAE UV.ExpandedNormalWord
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.Continuation.RoughCurvatureReadout

local instance : MeasurableSpace AngularProfile := borel _
local instance : BorelSpace AngularProfile := ⟨rfl⟩

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private def coefficientEval (ℓ : ℤ) : AngularProfile →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({toFun := fun g => fourierBasis.repr g ℓ,
      map_add' := fun g h => by rw [map_add]; rfl,
      map_smul' := fun c g => by rw [map_smul]; rfl} : AngularProfile →ₗ[ℂ] ℂ)
    1 (fun g => by
      simpa only [one_mul, fourierBasis.repr.norm_map] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (fourierBasis.repr g) ℓ)

theorem fourier_coefficient_continuous (ℓ : ℤ) :
    Continuous (fun g : AngularProfile => fourierCoeff g ℓ) := by
  have h := (coefficientEval ℓ).continuous
  change Continuous (fun g : AngularProfile => fourierBasis.repr g ℓ) at h
  simpa only [fourierBasis_repr] using h

theorem fourier_coefficient_aemeasurable (b : ℝ → AngularProfile)
    (hb : AEMeasurable b radialMeasure) (ℓ : ℤ) :
    AEMeasurable (fun r => fourierCoeff (b r) ℓ) radialMeasure :=
  (fourier_coefficient_continuous ℓ).measurable.comp_aemeasurable hb

theorem actual_duration_bound_measured_profiles {n : ℕ}
    (b : Fin (n + 2) → ℝ → AngularProfile)
    (hm : ∀ i, AEMeasurable (b i) radialMeasure)
    (M : Fin (n + 2) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ r ∂radialMeasure, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ≤ M i) :
    roughRadialDurationFirstCost canonicalNormalWordSpectra b ≤
      ENNReal.ofReal (((2 / 3) * sqrt (1 + Real.pi ^ 2 / 12)) ^ (n + 2) * ∏ i, M i) :=
  rough_curvature_duration_first_bound_ae b
    (fun i ℓ => fourier_coefficient_aemeasurable (b i) (hm i) ℓ) M hM hb

end UV.Continuation.RoughCurvatureReadout

run_cmd do
  if ← Lean.MonadLog.hasErrors then throwError "Measured profile source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[`UV.Continuation.RoughCurvatureReadout.fourier_coefficient_continuous,
    `UV.Continuation.RoughCurvatureReadout.fourier_coefficient_aemeasurable,
    `UV.Continuation.RoughCurvatureReadout.actual_duration_bound_measured_profiles]
  for name in roots do
    unless env.contains name do throwError "Missing measured profile root {name}"
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for name in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains name do
      throwError "Unapproved measured profile dependency {name}"
  Lean.logInfo m!"Measured profile audited roots: {roots.size}"
