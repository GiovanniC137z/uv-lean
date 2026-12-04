import UV.ChargedBridgeWilson
import Mathlib.MeasureTheory.Measure.WithDensity
import Lean.Util.CollectAxioms

/-! The actual joint marked-return measure, retaining the preparation
variable and the duration as separate coordinates.  Its duration marginal
is derived by Tonelli from the two transition-density factors. -/

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal

namespace UV.ChargedReturn

def returnDensity (r L : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * π * L)⁻¹ * exp (-L - r ^ 2 / L))

theorem returnDensity_measurable :
    Measurable (Function.uncurry returnDensity) := by
  unfold Function.uncurry returnDensity
  fun_prop

theorem returnDensity_gaussians (r : ℝ) {L : ℝ} (hL : 0 < L) :
    returnDensity r L = ENNReal.ofReal (wilsonNormalReturnDensity r L) := by
  rw [wilson_marked_return_density r hL]
  rfl

def jointMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (radius : Ω → ℝ) : Measure (Ω × ℝ) :=
  (μ.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
    (fun p => returnDensity (radius p.1) p.2)

def normalizedJoint {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (radius : Ω → ℝ) : Measure (Ω × ℝ) :=
  ((jointMeasure μ radius) univ)⁻¹ • jointMeasure μ radius

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {radius : Ω → ℝ}

theorem jointDensity_measurable (hr : Measurable radius) :
    Measurable (fun p : Ω × ℝ => returnDensity (radius p.1) p.2) :=
  returnDensity_measurable.comp ((hr.comp measurable_fst).prodMk measurable_snd)

theorem durationMeasure_eq (ν : Measure ℝ) :
    ChargedBridge.durationMeasure ν =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun L => ∫⁻ r, returnDensity r L ∂ν) := rfl

theorem jointMeasure_lintegral (hr : Measurable radius)
    (F : Ω × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂jointMeasure μ radius) =
      ∫⁻ ω, (∫⁻ L in Ioi (0 : ℝ), returnDensity (radius ω) L * F (ω, L)) ∂μ := by
  rw [jointMeasure, lintegral_withDensity_eq_lintegral_mul _
    (jointDensity_measurable hr) hF]
  exact lintegral_prod _ ((jointDensity_measurable hr).mul hF).aemeasurable

/-- The duration marginal retains the full preparation measure.  No
conditional probability is inserted at a fixed radius or duration. -/
theorem jointMeasure_duration_marginal [SFinite μ] (hr : Measurable radius) :
    Measure.map Prod.snd (jointMeasure μ radius) =
      ChargedBridge.durationMeasure (Measure.map radius μ) := by
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [lintegral_map hφ measurable_snd]
  change (∫⁻ p, (φ ∘ Prod.snd) p ∂jointMeasure μ radius) = _
  rw [jointMeasure_lintegral μ hr _ (hφ.comp measurable_snd)]
  rw [lintegral_lintegral_swap
    (((jointDensity_measurable hr).mul (hφ.comp measurable_snd)).aemeasurable)]
  rw [durationMeasure_eq, lintegral_withDensity_eq_lintegral_mul _
    returnDensity_measurable.lintegral_prod_left hφ]
  apply lintegral_congr
  intro L
  have hd : Measurable (fun r : ℝ => returnDensity r L) :=
    returnDensity_measurable.comp (measurable_id.prodMk measurable_const)
  change (∫⁻ x, ((fun r => returnDensity r L) ∘ radius) x * φ L ∂μ) =
    (∫⁻ r, returnDensity r L ∂Measure.map radius μ) * φ L
  rw [lintegral_mul_const _ (hd.comp hr), lintegral_map hd hr]
  rfl

theorem jointMeasure_mass [SFinite μ] (hr : Measurable radius) :
    jointMeasure μ radius univ =
      ChargedBridge.durationMeasure (Measure.map radius μ) univ := by
  rw [← jointMeasure_duration_marginal μ hr,
    Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]

theorem normalizedJoint_duration_marginal [SFinite μ] (hr : Measurable radius) :
    Measure.map Prod.snd (normalizedJoint μ radius) =
      ChargedBridge.normalizedDuration (Measure.map radius μ) := by
  rw [normalizedJoint, Measure.map_smul, jointMeasure_duration_marginal μ hr,
    jointMeasure_mass μ hr, ChargedBridge.normalizedDuration]

theorem jointMeasure_duration_positive_ae [SFinite μ] :
    ∀ᵐ p ∂jointMeasure μ radius, 0 < p.2 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)

theorem normalizedJoint_duration_positive_ae [SFinite μ] :
    ∀ᵐ p ∂normalizedJoint μ radius, 0 < p.2 :=
  Measure.ae_smul_measure (jointMeasure_duration_positive_ae μ) _

theorem jointMeasure_smul (a : ℝ≥0∞) :
    jointMeasure (a • μ) radius = a • jointMeasure μ radius := by
  rw [jointMeasure, Measure.prod_smul_left, withDensity_smul_measure]
  rfl

/-- An overall normalization of the preparation cancels against the
single final return normalization.  This does not permit a normalization
depending on the radius or on the duration. -/
theorem normalizedJoint_smul (a : ℝ≥0∞) (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    normalizedJoint (a • μ) radius = normalizedJoint μ radius := by
  rw [normalizedJoint, jointMeasure_smul, Measure.smul_apply, smul_eq_mul,
    smul_smul, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  unfold normalizedJoint
  congr 1
  calc
    a⁻¹ * (jointMeasure μ radius univ)⁻¹ * a =
        (a⁻¹ * a) * (jointMeasure μ radius univ)⁻¹ := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel ha0 hat, one_mul]

/-- The zero-order normalization criterion belongs to the actual joint
path measure, including preparations with no positive inverse moment. -/
theorem jointMeasure_normalization_iff [IsFiniteMeasure μ]
    (hr : Measurable radius) (hmem : ∀ᵐ ω ∂μ, radius ω ∈ Ioc (0 : ℝ) 1) :
    jointMeasure μ radius univ < ⊤ ↔
      (∫⁻ ω, ENNReal.ofReal (-log (radius ω)) ∂μ) < ⊤ := by
  have hm : ∀ᵐ r ∂Measure.map radius μ, r ∈ Ioc (0 : ℝ) 1 :=
    (ae_map_iff hr.aemeasurable measurableSet_Ioc).mpr hmem
  rw [jointMeasure_mass μ hr,
    ChargedBridge.duration_normalization_iff (Measure.map radius μ) hm,
    lintegral_map (by fun_prop) hr]

/-- The literal short-duration gamma formula, with the source's integer
inverse-distance order n and duration half-order n/2. -/
theorem source_short_clock_gamma (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ L in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (L ^ (-1 - (n : ℝ) / 2) * exp (-(r ^ 2 / L)))) =
      ENNReal.ofReal (r ^ (-(n : ℝ))) *
        ChargedBridge.upperGammaMass ((n : ℝ) / 2) (r ^ 2) := by
  have h := ChargedBridge.short_clock_gamma ((n : ℝ) / 2) hr
  have he : -2 * ((n : ℝ) / 2) = -(n : ℝ) := by ring
  simpa only [ChargedBridge.shortClockMass, he] using h

end UV.ChargedReturn

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Joint marked-return audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ChargedReturn.returnDensity_measurable,
    `UV.ChargedReturn.returnDensity_gaussians,
    `UV.ChargedReturn.jointDensity_measurable,
    `UV.ChargedReturn.durationMeasure_eq,
    `UV.ChargedReturn.jointMeasure_lintegral,
    `UV.ChargedReturn.jointMeasure_duration_marginal,
    `UV.ChargedReturn.jointMeasure_mass,
    `UV.ChargedReturn.normalizedJoint_duration_marginal,
    `UV.ChargedReturn.jointMeasure_duration_positive_ae,
    `UV.ChargedReturn.normalizedJoint_duration_positive_ae,
    `UV.ChargedReturn.jointMeasure_smul,
    `UV.ChargedReturn.normalizedJoint_smul,
    `UV.ChargedReturn.jointMeasure_normalization_iff,
    `UV.ChargedReturn.source_short_clock_gamma]
  for name in roots do
    unless env.contains name do throwError "Missing joint marked-return root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ChargedReturn).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionChargedReturnJoint"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved joint marked-return axiom {dependency}"
  Lean.logInfo m!"Joint marked-return roots passed: {roots.size}"
  Lean.logInfo m!"Joint marked-return namespace audit passed: {names.length}"
  Lean.logInfo m!"Joint marked-return transitive axioms: {state.axioms.toList}"
