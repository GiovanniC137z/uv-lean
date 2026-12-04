import UV.CompletionRootMagneticLandauTransform
import UV.UnboundedSourceTransport

/-! The actual maximal spectral graph transported by the constructed
spatial Landau transform. Its domain, graph equality, and a genuine
bounded-index/bounded-momentum graph core are derived here.

This is an operator on the literal spatial product L², with a constructed
unitary and explicit multiplier. Identifying the closure of the spatial
magnetic differential expression with this graph still requires the
differential/core bridge; this file does not replace that bridge by an
assumption or by a definition bearing the differential operator's name.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped InnerProductSpace ComplexConjugate
open UV.RootMagneticLandauTransform UV.RootMagneticPhysicalFourier

namespace UV.RootMagneticSpatialGraph

abbrev SpectralPoint := ℕ × Transverse
abbrev spectralMeasure : Measure SpectralPoint :=
  (Measure.count : Measure ℕ).prod (physicalMomentumMeasure Transverse)

/-- The magnetic momentum `k 0` labels degeneracy, and therefore does
not enter the energy. The two free momenta are `k 1` and `k 2`. -/
def landauEnergy (b v : ℝ) (z : SpectralPoint) : ℝ :=
  UV.RootMagnetic.landauLevel |b| z.1 + (z.2 1) ^ 2 + (z.2 2) ^ 2 + v ^ 2

theorem landauEnergy_measurable (b v : ℝ) : Measurable (landauEnergy b v) := by
  have hn : Measurable (fun z : SpectralPoint => (z.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
  unfold landauEnergy UV.RootMagnetic.landauLevel
  fun_prop

theorem landauEnergy_nonneg (b v : ℝ) (z : SpectralPoint) :
    0 ≤ landauEnergy b v z := by
  unfold landauEnergy UV.RootMagnetic.landauLevel
  positivity

/-- The cut coordinate bounds all three momenta, including the magnetic
degeneracy direction that does not occur in the energy. -/
def cutCoordinate (z : SpectralPoint) : ℝ :=
  1 + (z.1 : ℝ) + (z.2 0) ^ 2 + (z.2 1) ^ 2 + (z.2 2) ^ 2

theorem cutCoordinate_measurable : Measurable cutCoordinate := by
  have hn : Measurable (fun z : SpectralPoint => (z.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
  unfold cutCoordinate
  fun_prop

theorem cutCoordinate_pos (z : SpectralPoint) : 0 < cutCoordinate z := by
  unfold cutCoordinate
  positivity

theorem landauEnergy_admissible (b v : ℝ) :
    UV.sourceCoreAdmissible cutCoordinate (fun _ => 1)
      (fun z => (landauEnergy b v z : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp (landauEnergy_measurable b v), ?_⟩
  intro N
  refine ⟨(2 * ((N : ℝ) + 1) + 1) * |b| + 2 * ((N : ℝ) + 1) + v ^ 2, ?_⟩
  intro z hz
  have hcut : cutCoordinate z ≤ (N : ℝ) + 1 := hz.2.1
  have hn : (z.1 : ℝ) ≤ (N : ℝ) + 1 := by
    dsimp [cutCoordinate] at hcut
    nlinarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1), sq_nonneg (z.2 2)]
  have h₁ : (z.2 1) ^ 2 ≤ (N : ℝ) + 1 := by
    dsimp [cutCoordinate] at hcut
    nlinarith [Nat.cast_nonneg (α := ℝ) z.1, sq_nonneg (z.2 0), sq_nonneg (z.2 2)]
  have h₂ : (z.2 2) ^ 2 ≤ (N : ℝ) + 1 := by
    dsimp [cutCoordinate] at hcut
    nlinarith [Nat.cast_nonneg (α := ℝ) z.1, sq_nonneg (z.2 0), sq_nonneg (z.2 1)]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (landauEnergy_nonneg b v z)]
  unfold landauEnergy UV.RootMagnetic.landauLevel
  have hLevel : (2 * (z.1 : ℝ) + 1) * |b| ≤
      (2 * ((N : ℝ) + 1) + 1) * |b| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg b)
  linarith

/-- This graph is constructed on actual spatial L² via the already
constructed Fourier--centre-shift--Hermite unitary. -/
def spatialSpectralOperator {b : ℝ} (hb : b ≠ 0) (v : ℝ) :
    SpatialCarrier →ₗ.[ℂ] SpatialCarrier :=
  UV.sourceUnitaryRealMultiplier spectralMeasure (landauTransform hb) (landauEnergy b v)

theorem spatialSpectralOperator_selfAdjoint {b : ℝ} (hb : b ≠ 0) (v : ℝ) :
    IsSelfAdjoint (spatialSpectralOperator hb v) :=
  UV.sourceUnitaryRealMultiplier_selfAdjoint spectralMeasure (landauTransform hb)
    (landauEnergy b v) (landauEnergy_measurable b v)

/-- The domain is maximal: multiplying the actual Landau coefficients
by the displayed energy must remain square integrable. -/
theorem spatialSpectralOperator_domain {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (f : SpatialCarrier) :
    f ∈ (spatialSpectralOperator hb v).domain ↔
      MemLp (fun z => (landauEnergy b v z : ℂ) * landauTransform hb f z)
        2 spectralMeasure := Iff.rfl

private theorem realMultiplier_graph (w : SpectralPoint → ℝ)
    (f g : LandauCarrier) :
    (f, g) ∈ (UV.sourceL2Multiplier spectralMeasure (fun z => (w z : ℂ))).graph ↔
      ∀ᵐ z ∂spectralMeasure, g z = (w z : ℂ) * f z := by
  let K := UV.sourceL2Multiplier spectralMeasure (fun z => (w z : ℂ))
  constructor
  · intro hp
    obtain ⟨d, hd, hg⟩ := K.mem_graph_iff.mp hp
    change (d : LandauCarrier) = f at hd
    change K d = g at hg
    rw [← hg, ← hd]
    exact UV.sourceL2Multiplier_coe _ _ d
  · intro hg
    have he : (fun z => (w z : ℂ) * f z) =ᵐ[spectralMeasure] ⇑g := by
      filter_upwards [hg] with z hz using hz.symm
    have hd : f ∈ K.domain := (memLp_congr_ae he).mpr (Lp.memLp g)
    refine K.mem_graph_iff.mpr ⟨⟨f, hd⟩, rfl, Lp.ext ?_⟩
    exact (UV.sourceL2Multiplier_coe _ _ _).trans he

theorem spatialSpectralOperator_graph {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (f g : SpatialCarrier) :
    (f, g) ∈ (spatialSpectralOperator hb v).graph ↔
      ∀ᵐ z ∂spectralMeasure,
        landauTransform hb g z = (landauEnergy b v z : ℂ) * landauTransform hb f z := by
  change (f, g) ∈ (UV.sourceUnitaryConjugate (landauTransform hb)
    (UV.sourceL2Multiplier spectralMeasure (fun z => (landauEnergy b v z : ℂ)))).graph ↔ _
  rw [UV.sourceUnitaryConjugate_graph_mem_iff]
  exact realMultiplier_graph (landauEnergy b v) _ _

/-- Counting measure upgrades the product almost-everywhere assertion
to a coefficient identity for every Landau index and almost every momentum. -/
theorem spatialSpectralOperator_graph_coefficients {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (f g : SpatialCarrier) :
    (f, g) ∈ (spatialSpectralOperator hb v).graph ↔
      ∀ n : ℕ, ∀ᵐ k ∂physicalMomentumMeasure Transverse,
        landauTransform hb g (n, k) =
          (landauEnergy b v (n, k) : ℂ) * landauTransform hb f (n, k) := by
  rw [spatialSpectralOperator_graph]
  have hmeas : MeasurableSet {z : SpectralPoint |
      landauTransform hb g z = (landauEnergy b v z : ℂ) * landauTransform hb f z} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((Complex.measurable_ofReal.comp (landauEnergy_measurable b v)).mul
        (Lp.stronglyMeasurable _).measurable)
  exact (ae_prod_iff_ae_ae hmeas).trans (by simp only [Measure.ae_count_iff])

def spatialSpectralCore {b : ℝ} (hb : b ≠ 0) : Submodule ℂ SpatialCarrier :=
  (UV.sourceJointCore spectralMeasure cutCoordinate (fun _ => 1)).comap
    (landauTransform hb).toLinearEquiv.toLinearMap

/-- Both the vector and its multiplier image converge under the
bounded spectral cuts. Thus this is a graph core, not merely a dense
subspace of the ambient spatial Hilbert space. -/
theorem spatialSpectralCore_hasCore {b : ℝ} (hb : b ≠ 0) (v : ℝ) :
    (spatialSpectralOperator hb v).HasCore (spatialSpectralCore hb) := by
  exact UV.sourceUnitaryRealMultiplier_hasCore spectralMeasure (landauTransform hb)
    cutCoordinate_measurable measurable_const
    (Eventually.of_forall cutCoordinate_pos) (Eventually.of_forall (fun _ => zero_lt_one))
    (landauEnergy_measurable b v) (landauEnergy_admissible b v)

end UV.RootMagneticSpatialGraph

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the spatial spectral-graph proof audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticSpatialGraph.landauEnergy_measurable,
    `UV.RootMagneticSpatialGraph.landauEnergy_nonneg,
    `UV.RootMagneticSpatialGraph.cutCoordinate_measurable,
    `UV.RootMagneticSpatialGraph.cutCoordinate_pos,
    `UV.RootMagneticSpatialGraph.landauEnergy_admissible,
    `UV.RootMagneticSpatialGraph.spatialSpectralOperator_selfAdjoint,
    `UV.RootMagneticSpatialGraph.spatialSpectralOperator_domain,
    `UV.RootMagneticSpatialGraph.spatialSpectralOperator_graph,
    `UV.RootMagneticSpatialGraph.spatialSpectralOperator_graph_coefficients,
    `UV.RootMagneticSpatialGraph.spatialSpectralCore_hasCore
  ]
  for name in roots do
    unless env.contains name do throwError "Missing spatial spectral-graph theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticSpatialGraph).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticSpatialGraph"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved spatial spectral-graph axiom {name}"
  Lean.logInfo m!"Spatial spectral-graph public roots: {roots.size}"
  Lean.logInfo m!"Spatial spectral-graph compiled declarations: {names.length}"
  Lean.logInfo m!"Spatial spectral-graph transitive axioms: {state.axioms.toList}"
