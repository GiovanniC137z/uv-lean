import UV.CompletionRootMagneticInverseFourier
import UV.CompletionRootMagneticDifferentialClosure

/-! Actual zero-field four-dimensional differential realization under
the same physical Fourier normalization. Compact smooth momentum
amplitudes have literal Schwartz inverse transforms. Their differential
images and an explicit imaginary resolvent prove the complete graph
closure of -Δ+v², rather than assuming a free Fourier multiplier identity.
-/

noncomputable section
open scoped SchwartzMap
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate FourierTransform ContDiff
open UV.RootMagneticPhysicalFourier UV.RootMagneticInverseFourier
open UV.RootMagneticGraphCoreCriterion UV.RootMagneticDifferentialCore

namespace UV.RootMagneticFreeGraph

abbrev FourSpace := EuclideanSpace ℝ (Fin 4)
abbrev FreeCarrier := Lp ℂ 2 (volume : Measure FourSpace)
abbrev FreeMomentumCarrier := Lp ℂ 2 (physicalMomentumMeasure FourSpace)
abbrev FreeAmplitude := {f : 𝓢(FourSpace, ℂ) // HasCompactSupport (f : FourSpace → ℂ)}

def freeEnergy (v : ℝ) (k : FourSpace) : ℝ := ‖k‖ ^ 2 + v ^ 2

theorem freeEnergy_measurable (v : ℝ) : Measurable (freeEnergy v) := by
  unfold freeEnergy
  fun_prop

theorem freeEnergy_nonneg (v : ℝ) (k : FourSpace) : 0 ≤ freeEnergy v k := by
  unfold freeEnergy
  positivity

private theorem freeEnergy_smooth (v : ℝ) : ContDiff ℝ ∞ (freeEnergy v) := by
  exact (contDiff_norm_sq ℝ).add contDiff_const

def freeAmplitudeToLp (f : FreeAmplitude) : FreeMomentumCarrier :=
  f.val.toLp 2 (physicalMomentumMeasure FourSpace)

theorem freeAmplitudeToLp_dense : DenseRange freeAmplitudeToLp :=
  UV.RootMagneticL2Fourier.compact_schwartz_toL2_dense (physicalMomentumMeasure FourSpace)

def freeWeightedAmplitude (v : ℝ) (f : FreeAmplitude) : FreeAmplitude := by
  let g : FourSpace → ℂ := fun k => (freeEnergy v k : ℂ) * f.val k
  have hg : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp (freeEnergy_smooth v)).mul (f.val.smooth ⊤)
  have hs : HasCompactSupport g := f.property.mul_left
  exact ⟨hs.toSchwartzMap hg, hs⟩

def freeResolvedAmplitude (v : ℝ) (f : FreeAmplitude) : FreeAmplitude := by
  let g : FourSpace → ℂ := fun k => ((freeEnergy v k : ℂ) + Complex.I)⁻¹ * f.val k
  have hn (k : FourSpace) : (freeEnergy v k : ℂ) + Complex.I ≠ 0 :=
    (UV.source_real_shift_bounds (freeEnergy v k) Complex.I (by simp) (by simp)).1
  have hg : ContDiff ℝ ∞ g :=
    (((Complex.ofRealCLM.contDiff.comp (freeEnergy_smooth v)).add contDiff_const).inv hn).mul (f.val.smooth ⊤)
  have hs : HasCompactSupport g := f.property.mul_left
  exact ⟨hs.toSchwartzMap hg, hs⟩

def freeSpectralCore : Submodule ℂ FreeMomentumCarrier :=
  Submodule.span ℂ (range freeAmplitudeToLp)

private theorem free_amplitude_weighted_ae (v : ℝ) (f : FreeAmplitude) :
    (fun k => (freeEnergy v k : ℂ) * freeAmplitudeToLp f k) =ᵐ[physicalMomentumMeasure FourSpace]
      ⇑(freeAmplitudeToLp (freeWeightedAmplitude v f)) := by
  filter_upwards [f.val.coeFn_toLp 2 (physicalMomentumMeasure FourSpace),
    (freeWeightedAmplitude v f).val.coeFn_toLp 2 (physicalMomentumMeasure FourSpace)]
    with k hf hw
  unfold freeAmplitudeToLp
  rw [hf, hw]
  rfl

theorem freeAmplitude_mem_domain (v : ℝ) (f : FreeAmplitude) :
    freeAmplitudeToLp f ∈ (realMultiplier (physicalMomentumMeasure FourSpace) (freeEnergy v)).domain :=
  (memLp_congr_ae (free_amplitude_weighted_ae v f)).mpr (Lp.memLp _)

theorem freeAmplitude_image (v : ℝ) (f : FreeAmplitude) :
    realMultiplier (physicalMomentumMeasure FourSpace) (freeEnergy v)
      ⟨freeAmplitudeToLp f, freeAmplitude_mem_domain v f⟩ =
        freeAmplitudeToLp (freeWeightedAmplitude v f) := by
  apply Lp.ext
  exact (UV.sourceL2Multiplier_coe _ _ _).trans (free_amplitude_weighted_ae v f)

private theorem freeSpectralCore_le_domain (v : ℝ) :
    freeSpectralCore ≤ (realMultiplier (physicalMomentumMeasure FourSpace) (freeEnergy v)).domain := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl⟩
  exact freeAmplitude_mem_domain v f

private theorem free_resolvent (v : ℝ) (f : FreeAmplitude) :
    realMultiplier (physicalMomentumMeasure FourSpace) (freeEnergy v)
      ⟨freeAmplitudeToLp (freeResolvedAmplitude v f),
        freeAmplitude_mem_domain v (freeResolvedAmplitude v f)⟩ +
      Complex.I • freeAmplitudeToLp (freeResolvedAmplitude v f) = freeAmplitudeToLp f := by
  rw [freeAmplitude_image]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add
    (freeAmplitudeToLp (freeWeightedAmplitude v (freeResolvedAmplitude v f)))
      (Complex.I • freeAmplitudeToLp (freeResolvedAmplitude v f)),
    Lp.coeFn_smul Complex.I (freeAmplitudeToLp (freeResolvedAmplitude v f)),
    (freeWeightedAmplitude v (freeResolvedAmplitude v f)).val.coeFn_toLp 2
      (physicalMomentumMeasure FourSpace),
    (freeResolvedAmplitude v f).val.coeFn_toLp 2 (physicalMomentumMeasure FourSpace),
    f.val.coeFn_toLp 2 (physicalMomentumMeasure FourSpace)] with k ha hs hw hr hf
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]
  unfold freeAmplitudeToLp
  rw [hw, hr, hf]
  change (freeEnergy v k : ℂ) * (((freeEnergy v k : ℂ) + Complex.I)⁻¹ * f.val k) +
    Complex.I * (((freeEnergy v k : ℂ) + Complex.I)⁻¹ * f.val k) = f.val k
  rw [← add_mul, ← mul_assoc, mul_inv_cancel₀
    (UV.source_real_shift_bounds (freeEnergy v k) Complex.I (by simp) (by simp)).1, one_mul]

theorem freeSpectralCore_hasCore (v : ℝ) :
    (realMultiplier (physicalMomentumMeasure FourSpace) (freeEnergy v)).HasCore freeSpectralCore := by
  apply realMultiplier_hasCore_of_dense_shift _ _ (freeEnergy_measurable v)
    freeSpectralCore (freeSpectralCore_le_domain v)
  apply freeAmplitudeToLp_dense.mono
  rintro _ ⟨f, rfl⟩
  let g := freeAmplitudeToLp (freeResolvedAmplitude v f)
  refine ⟨⟨g, Submodule.subset_span ⟨freeResolvedAmplitude v f, rfl⟩⟩, ?_⟩
  exact free_resolvent v f

def freeOperator (v : ℝ) : FreeCarrier →ₗ.[ℂ] FreeCarrier :=
  UV.sourceUnitaryRealMultiplier (physicalMomentumMeasure FourSpace) physicalFourier (freeEnergy v)

theorem freeOperator_selfAdjoint (v : ℝ) : IsSelfAdjoint (freeOperator v) :=
  UV.sourceUnitaryRealMultiplier_selfAdjoint _ _ _ (freeEnergy_measurable v)

theorem freeOperator_graph (v : ℝ) (f g : FreeCarrier) :
    (f, g) ∈ (freeOperator v).graph ↔
      ∀ᵐ k ∂physicalMomentumMeasure FourSpace,
        physicalFourier g k = (freeEnergy v k : ℂ) * physicalFourier f k := by
  change (f, g) ∈ (UV.sourceUnitaryConjugate physicalFourier
    (UV.sourceL2Multiplier (physicalMomentumMeasure FourSpace) (fun k => (freeEnergy v k : ℂ)))).graph ↔ _
  rw [UV.sourceUnitaryConjugate_graph_mem_iff]
  let T := UV.sourceL2Multiplier (physicalMomentumMeasure FourSpace) (fun k => (freeEnergy v k : ℂ))
  constructor
  · intro hp
    obtain ⟨d, hd, hg⟩ := T.mem_graph_iff.mp hp
    change (d : FreeMomentumCarrier) = physicalFourier f at hd
    change T d = physicalFourier g at hg
    rw [← hg, ← hd]
    exact UV.sourceL2Multiplier_coe _ _ d
  · intro he
    change ⇑(physicalFourier g) =ᵐ[physicalMomentumMeasure FourSpace]
      (fun k => (freeEnergy v k : ℂ) * physicalFourier f k) at he
    have hd : physicalFourier f ∈ T.domain :=
      (memLp_congr_ae he.symm).mpr (Lp.memLp (physicalFourier g))
    refine T.mem_graph_iff.mpr ⟨⟨physicalFourier f, hd⟩, rfl, Lp.ext ?_⟩
    exact (UV.sourceL2Multiplier_coe _ _ _).trans he.symm

def freePartial (j : Fin 4) : 𝓢(FourSpace, ℂ) →L[ℂ] 𝓢(FourSpace, ℂ) :=
  SchwartzMap.pderivCLM ℂ (EuclideanSpace.single j 1)

/-- This uses the actual Fréchet directional partial derivatives,
twice in each of the four orthonormal coordinate directions. -/
def freeSchwartzDifferential (v : ℝ) (f : 𝓢(FourSpace, ℂ)) : 𝓢(FourSpace, ℂ) :=
  (-1 : ℂ) • (∑ j : Fin 4, freePartial j (freePartial j f)) + ((v ^ 2 : ℝ) : ℂ) • f

theorem freeSchwartzDifferential_apply (v : ℝ) (f : 𝓢(FourSpace, ℂ)) (x : FourSpace) :
    freeSchwartzDifferential v f x =
      -(∑ j : Fin 4, fderiv ℝ
        (fun y => fderiv ℝ (f : FourSpace → ℂ) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single j 1)) + (v ^ 2 : ℝ) * f x := by
  simp only [freeSchwartzDifferential, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, neg_one_mul]
  rfl

theorem physicalFourier_freeDifferential (v : ℝ) (f : 𝓢(FourSpace, ℂ)) (k : FourSpace) :
    physicalFourierIntegral (freeSchwartzDifferential v f) k =
      (freeEnergy v k : ℂ) * physicalFourierIntegral f k := by
  have hsum : physicalFourierIntegral ((∑ j : Fin 4, freePartial j (freePartial j f)) : 𝓢(FourSpace, ℂ)) k =
      ∑ j : Fin 4, physicalFourierIntegral (freePartial j (freePartial j f)) k := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      physicalFourier_schwartz_add]
  have hsecond (j : Fin 4) :
      physicalFourierIntegral (freePartial j (freePartial j f)) k =
        -((k j : ℂ) ^ 2) * physicalFourierIntegral f k := by
    simpa only [freePartial, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial, one_mul] using
        physicalFourier_pderiv_twice f (EuclideanSpace.single j 1) k
  unfold freeSchwartzDifferential
  rw [physicalFourier_schwartz_add, physicalFourier_schwartz_smul,
    physicalFourier_schwartz_smul, hsum]
  simp_rw [hsecond]
  have hnorm : (‖k‖ ^ 2 : ℝ) = ∑ j : Fin 4, (k j) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  unfold freeEnergy
  rw [hnorm]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  ring

theorem freeSchwartz_graph (v : ℝ) (f : 𝓢(FourSpace, ℂ)) :
    (f.toLp 2 volume, (freeSchwartzDifferential v f).toLp 2 volume) ∈ (freeOperator v).graph := by
  rw [freeOperator_graph]
  filter_upwards [physicalFourier_schwartz_ae f,
    physicalFourier_schwartz_ae (freeSchwartzDifferential v f)] with k hf hd
  rw [hf, hd, physicalFourier_freeDifferential]

def freeSpatialCore : Submodule ℂ FreeCarrier :=
  freeSpectralCore.comap (physicalFourier (V := FourSpace)).toLinearEquiv.toLinearMap

theorem freeSpatialCore_hasCore (v : ℝ) : (freeOperator v).HasCore freeSpatialCore :=
  UV.sourceUnitaryConjugate_hasCore physicalFourier
    (realMultiplier (physicalMomentumMeasure FourSpace) (freeEnergy v)) freeSpectralCore
    (UV.sourceL2Multiplier_real_selfAdjoint _ _ (freeEnergy_measurable v)).isClosed
    (freeSpectralCore_hasCore v)

def freeLiteralCoreVector (f : FreeAmplitude) : FreeCarrier :=
  (inverseCompactSchwartz f.val f.property).toLp 2 volume

def freeLiteralCoreImage (v : ℝ) (f : FreeAmplitude) : FreeCarrier :=
  (freeSchwartzDifferential v (inverseCompactSchwartz f.val f.property)).toLp 2 volume

def freeLiteralCore : Submodule ℂ FreeCarrier :=
  Submodule.span ℂ (range freeLiteralCoreVector)

theorem freeLiteralCore_eq : freeLiteralCore = freeSpatialCore := by
  have he : freeLiteralCoreVector = fun f : FreeAmplitude => physicalFourier.symm (freeAmplitudeToLp f) := by
    funext f
    exact inverseCompactSchwartz_toLp f.val f.property
  unfold freeLiteralCore freeSpatialCore freeSpectralCore
  rw [he, Submodule.comap_equiv_eq_map_symm, Submodule.map_span, ← Set.range_comp]
  rfl

def freeLiteralGraph (v : ℝ) : Submodule ℂ (FreeCarrier × FreeCarrier) :=
  Submodule.span ℂ (range (fun f : FreeAmplitude => (freeLiteralCoreVector f, freeLiteralCoreImage v f)))

theorem freeLiteralGraph_closure (v : ℝ) :
    (freeLiteralGraph v).topologicalClosure = (freeOperator v).graph := by
  have he : freeLiteralGraph v = ((freeOperator v).domRestrict freeLiteralCore).graph :=
    (UV.RootMagneticDifferentialClosure.restricted_graph_span (freeOperator v)
      freeLiteralCoreVector (freeLiteralCoreImage v)
      (fun f => freeSchwartz_graph v (inverseCompactSchwartz f.val f.property))).symm
  rw [he, freeLiteralCore_eq]
  have hc := (freeOperator_selfAdjoint v).isClosed
  have hclose := hc.isClosable.leIsClosable
    (LinearPMap.domRestrict_le (f := freeOperator v) (S := freeSpatialCore))
  rw [hclose.graph_closure_eq_closure_graph, (freeSpatialCore_hasCore v).closure_eq]

end UV.RootMagneticFreeGraph

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the actual free spatial graph audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticFreeGraph.freeEnergy_measurable,
    `UV.RootMagneticFreeGraph.freeEnergy_nonneg,
    `UV.RootMagneticFreeGraph.freeAmplitudeToLp_dense,
    `UV.RootMagneticFreeGraph.freeAmplitude_mem_domain,
    `UV.RootMagneticFreeGraph.freeAmplitude_image,
    `UV.RootMagneticFreeGraph.freeSpectralCore_hasCore,
    `UV.RootMagneticFreeGraph.freeOperator_selfAdjoint,
    `UV.RootMagneticFreeGraph.freeOperator_graph,
    `UV.RootMagneticFreeGraph.freeSchwartzDifferential_apply,
    `UV.RootMagneticFreeGraph.physicalFourier_freeDifferential,
    `UV.RootMagneticFreeGraph.freeSchwartz_graph,
    `UV.RootMagneticFreeGraph.freeSpatialCore_hasCore,
    `UV.RootMagneticFreeGraph.freeLiteralCore_eq,
    `UV.RootMagneticFreeGraph.freeLiteralGraph_closure
  ]
  for name in roots do
    unless env.contains name do throwError "Missing actual free spatial graph theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticFreeGraph).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticFreeGraph"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved actual free spatial graph axiom {name}"
  Lean.logInfo m!"Actual free spatial graph public roots: {roots.size}"
  Lean.logInfo m!"Actual free spatial graph compiled declarations: {names.length}"
  Lean.logInfo m!"Actual free spatial graph transitive axioms: {state.axioms.toList}"
