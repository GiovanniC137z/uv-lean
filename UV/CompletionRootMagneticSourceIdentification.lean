import UV.CompletionRootMagneticBackgroundAction
import UV.CompletionRootMagneticActualResponse
import UV.CompletionRootMagneticVectorClosure

/-! Explicit source identifications: the four-dimensional coordinate
chart and its Lebesgue/L² normalization, the literal scalar differential
expression in that chart, the five-component spin indexing, and the
root-pair response with magnetic and zero-field traces taken over the
same physical region. All analytic identities used here are derived in
the preceding constructive modules.
-/

noncomputable section
open scoped ENNReal
open scoped SchwartzMap
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open UV.RootMagnetic UV.RootMagneticLandauTransform UV.RootMagneticSpatialGraph
open UV.RootMagneticFreeGraph UV.RootMagneticLocalTrace
open UV.RootMagneticDifferentialAction UV.RootMagneticCovariantSchwartz
open UV.RootMagneticBackgroundAction UV.RootMagneticActualResponse
open UV.RootMagneticFiniteBlocks

namespace UV.RootMagneticSourceIdentification

def fourCoordinates : FourSpace ≃ᵐ ℝ × Transverse :=
  (EuclideanSpace.measurableEquiv (Fin 4)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin 3)).symm))

theorem fourCoordinates_apply (x : FourSpace) :
    fourCoordinates x = (x 0, WithLp.toLp 2 (fun j : Fin 3 => x j.succ)) := rfl

theorem fourCoordinates_volume :
    MeasurePreserving fourCoordinates (volume : Measure FourSpace) spatialMeasure := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).symm).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).comp
        (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)))
  simpa only [Measure.volume_eq_prod] using h

def coordinateUnitary : SpatialCarrier ≃ₗᵢ[ℂ] FreeCarrier where
  __ := Lp.compMeasurePreservingₗᵢ ℂ fourCoordinates fourCoordinates_volume
  invFun := Lp.compMeasurePreserving fourCoordinates.symm fourCoordinates_volume.symm
  left_inv f := by
    apply Lp.ext
    have hPull := fourCoordinates_volume.symm.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f fourCoordinates_volume)
    exact (Lp.coeFn_compMeasurePreserving _ fourCoordinates_volume.symm).trans
      (hPull.trans (by simp [Function.comp_def]))
  right_inv f := by
    apply Lp.ext
    have hPull := fourCoordinates_volume.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f fourCoordinates_volume.symm)
    exact (Lp.coeFn_compMeasurePreserving _ fourCoordinates_volume).trans
      (hPull.trans (by simp [Function.comp_def]))

theorem coordinateUnitary_ae (f : SpatialCarrier) :
    ⇑(coordinateUnitary f) =ᵐ[volume] fun x => f (fourCoordinates x) :=
  Lp.coeFn_compMeasurePreserving f fourCoordinates_volume

theorem fourCoordinates_measure_preimage (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) :
    (volume : Measure FourSpace) (fourCoordinates ⁻¹' S) = spatialMeasure S := by
  rw [← fourCoordinates_volume.map_eq, Measure.map_apply fourCoordinates.measurable hS]

theorem coordinateUnitary_localProjection (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (f : SpatialCarrier) :
    coordinateUnitary (localProjection spatialMeasure S hS f) =
      localProjection volume (fourCoordinates ⁻¹' S) (hS.preimage fourCoordinates.measurable)
        (coordinateUnitary f) := by
  apply Lp.ext
  have hPull := fourCoordinates_volume.quasiMeasurePreserving.ae_eq_comp
    (localProjection_ae spatialMeasure S hS f)
  filter_upwards [coordinateUnitary_ae (localProjection spatialMeasure S hS f),
    localProjection_ae volume (fourCoordinates ⁻¹' S) (hS.preimage fourCoordinates.measurable)
      (coordinateUnitary f), coordinateUnitary_ae f, hPull] with x hu hp hf hcut
  simp only [Function.comp_apply] at hcut
  rw [hu, hp, hcut]
  by_cases hx : fourCoordinates x ∈ S <;> simp [Set.mem_preimage, hx, hf]

theorem fourCoordinates_radial_line (x : FourSpace) (r : ℝ) :
    fourCoordinates.symm (r, (fourCoordinates x).2) =
      x + (r - x 0) • EuclideanSpace.single 0 1 := by
  apply fourCoordinates.injective
  rw [fourCoordinates.apply_symm_apply, fourCoordinates_apply, fourCoordinates_apply]
  apply Prod.ext
  · simp
  · ext j
    fin_cases j <;> simp

theorem fourCoordinates_transverse_line (x : FourSpace) (j : Fin 3) (t : ℝ) :
    fourCoordinates.symm ((fourCoordinates x).1,
      (fourCoordinates x).2 + t • EuclideanSpace.single j 1) =
        x + t • EuclideanSpace.single j.succ 1 := by
  apply fourCoordinates.injective
  rw [fourCoordinates.apply_symm_apply]
  simp only [fourCoordinates_apply]
  apply Prod.ext
  · fin_cases j <;> simp
  · ext k
    fin_cases j <;> fin_cases k <;> simp

private theorem schwartz_line_derivative (f : 𝓢(FourSpace, ℂ)) (x : FourSpace)
    (j : Fin 4) (t : ℝ) :
    deriv (fun s : ℝ => f (x + s • EuclideanSpace.single j 1)) t =
      freePartial j f (x + t • EuclideanSpace.single j 1) := by
  have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single j 1)).const_add x
  exact ((f.hasFDerivAt _).comp_hasDerivAt t hline).deriv

private theorem schwartz_line_second (f : 𝓢(FourSpace, ℂ)) (x : FourSpace) (j : Fin 4) :
    deriv (deriv (fun s : ℝ => f (x + s • EuclideanSpace.single j 1))) 0 =
      freePartial j (freePartial j f) x := by
  rw [funext (schwartz_line_derivative f x j), schwartz_line_derivative]
  simp

/-- The scalar differential formula used by the actual Landau graph
is precisely the covariant square derived from the physical action,
in the measure-preserving line-times-three coordinate chart. -/
theorem magneticDifferential_schwartz_chart (b v : ℝ) (f : 𝓢(FourSpace, ℂ)) (x : FourSpace) :
    magneticDifferential b v (fun p => f (fourCoordinates.symm p)) (fourCoordinates x) =
      magneticTestScalar b v f x := by
  have hr : deriv (deriv (fun r : ℝ => f (fourCoordinates.symm (r, (fourCoordinates x).2))))
      (fourCoordinates x).1 = freePartial 0 (freePartial 0 f) x := by
    simp_rw [fourCoordinates_radial_line]
    have h1 : deriv (fun r : ℝ => f (x + (r - x 0) • EuclideanSpace.single 0 1)) =
        fun r => deriv (fun s : ℝ => f (x + s • EuclideanSpace.single 0 1)) (r - x 0) := by
      funext r
      exact deriv_comp_sub_const (fun s : ℝ => f (x + s • EuclideanSpace.single 0 1)) (x 0) r
    rw [h1, deriv_comp_sub_const, fourCoordinates_apply]
    simp only [sub_self]
    exact schwartz_line_second f x 0
  have ht1 (j : Fin 3) :
      transverseFirst (fun p => f (fourCoordinates.symm p)) j (fourCoordinates x) =
        freePartial j.succ f x := by
    unfold transverseFirst
    simp_rw [fourCoordinates_transverse_line]
    rw [schwartz_line_derivative]
    simp
  have ht2 (j : Fin 3) :
      transverseSecond (fun p => f (fourCoordinates.symm p)) j (fourCoordinates x) =
        freePartial j.succ (freePartial j.succ f) x := by
    unfold transverseSecond
    simp_rw [fourCoordinates_transverse_line]
    exact schwartz_line_second f x j.succ
  rw [magneticDifferential, hr, ht1, ht2, ht2, ht2,
    magneticTestScalar_formula]
  simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply]
  rw [fourCoordinates.symm_apply_apply]
  simp only [freeSchwartzDifferential, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul,
    coordinateMultiplier_apply, fourCoordinates_apply]
  push_cast
  ring

def rootIndex : RootPolarization ≃ Fin 5 := finSumFinEquiv

theorem rootCartanSpin_source_entries (b : ℝ) (i j : RootPolarization) :
    rootCartanSpin b i j =
      -2 * Complex.I * (curvatureCoefficient b (rootIndex i) (rootIndex j) : ℂ) := by
  have reindex : ∀ (i j : Fin 5), rootCartanSpin b (rootIndex.symm i) (rootIndex.symm j) =
      -2 * Complex.I * (curvatureCoefficient b i j : ℂ) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | (change (0 : ℂ) = -2 * Complex.I * ((0 : ℝ) : ℂ); simp) |
        (change 2 * Complex.I * (b : ℂ) = -2 * Complex.I * ((-b : ℝ) : ℂ); push_cast; ring)
  simpa only [Equiv.symm_apply_apply] using reindex (rootIndex i) (rootIndex j)

/-- The same five-component spin coefficient arises from the concrete
covariant Hessian. The third unshifted component is the normal one. -/
theorem concrete_hessian_scalar_spin (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ)) (j : Fin 5) :
    UV.RootMagnetic.rootVectorHessian (testCovariant b v) (testCurvature b)
      (fun i => testEquiv (a i)) j =
      testEquiv (magneticTestScalar b v (a j) +
        ∑ i : Fin 5, (-2 * Complex.I * (curvatureCoefficient b j i : ℂ)) • a i) := by
  have hcurv (i : Fin 5) :
      (2 : ℝ) • testCurvature b j i (testEquiv (a i)) =
        testEquiv ((2 * Complex.I * (curvatureCoefficient b j i : ℂ)) • a i) := by
    rw [testCurvature, ← IsScalarTower.algebraMap_smul ℂ (2 : ℝ), smul_smul, map_smul]
    norm_num
    congr 1
    ring
  unfold UV.RootMagnetic.rootVectorHessian
  simp only [testCovariant_equiv, hcurv, ← map_neg, ← map_sub, ← map_sum]
  apply congrArg testEquiv
  simp only [magneticTestScalar, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    neg_smul, neg_mul]
  simp only [map_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem magneticTestScalar_normal_sign (b v : ℝ) (f : 𝓢(FourSpace, ℂ)) :
    magneticTestScalar b (-v) f = magneticTestScalar b v f := by
  rw [magneticTestScalar_formula, magneticTestScalar_formula]
  simp only [freeSchwartzDifferential, neg_sq]

def commonRegionRootPairHeat (b v t : ℝ) (S : Set (ℝ × Transverse))
    (hS : MeasurableSet S) : ℝ :=
  actualRootPairHeat b v t S hS (fourCoordinates ⁻¹' S)
    (hS.preimage fourCoordinates.measurable)

theorem common_region_root_heat_formula (b v : ℝ) {t : ℝ} (ht : 0 < t)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hfin : spatialMeasure S ≠ ∞) (hvol : spatialMeasure.real S ≠ 0) :
    commonRegionRootPairHeat b v t S hS =
      Real.exp (-t * v ^ 2) / (4 * Real.pi * t) ^ 2 * heatBracket (b * t) := by
  have hm := fourCoordinates_measure_preimage S hS
  exact actual_root_pair_heat_formula b v ht S hS hfin hvol
    (fourCoordinates ⁻¹' S) (hS.preimage fourCoordinates.measurable)
    (by rwa [hm]) (by simpa only [Measure.real, hm] using hvol)

theorem source_root_action_response (v : ℝ) {ε T : ℝ} (hε : 0 < ε) (hT : ε < T)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hfin : spatialMeasure S ≠ ∞) (hvol : spatialMeasure.real S ≠ 0) :
    Tendsto (fun b => (∫ t in Ioc ε T, -commonRegionRootPairHeat b v t S hS / t) / b ^ 2)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (-(7 / (2 * (4 * Real.pi) ^ 2)) * ∫ t in Ioc ε T, Real.exp (-t * v ^ 2) / t)) := by
  have hm := fourCoordinates_measure_preimage S hS
  exact actual_root_action_response v hε hT S hS hfin hvol
    (fourCoordinates ⁻¹' S) (hS.preimage fourCoordinates.measurable)
    (by rwa [hm]) (by simpa only [Measure.real, hm] using hvol)

end UV.RootMagneticSourceIdentification

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the magnetic source-identification audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticSourceIdentification.fourCoordinates_apply,
    `UV.RootMagneticSourceIdentification.fourCoordinates_volume,
    `UV.RootMagneticSourceIdentification.coordinateUnitary_ae,
    `UV.RootMagneticSourceIdentification.fourCoordinates_measure_preimage,
    `UV.RootMagneticSourceIdentification.coordinateUnitary_localProjection,
    `UV.RootMagneticSourceIdentification.fourCoordinates_radial_line,
    `UV.RootMagneticSourceIdentification.fourCoordinates_transverse_line,
    `UV.RootMagneticSourceIdentification.magneticDifferential_schwartz_chart,
    `UV.RootMagneticSourceIdentification.rootCartanSpin_source_entries,
    `UV.RootMagneticSourceIdentification.concrete_hessian_scalar_spin,
    `UV.RootMagneticSourceIdentification.magneticTestScalar_normal_sign,
    `UV.RootMagneticSourceIdentification.common_region_root_heat_formula,
    `UV.RootMagneticSourceIdentification.source_root_action_response,
    `UV.RootMagneticBackgroundAction.concrete_background_action_hessian,
    `UV.RootMagneticVectorClosure.vector_heat_generator_literal_graph,
    `UV.RootMagnetic.root_proper_time_not_integrable,
    `UV.RootMagnetic.root_proper_time_log_bounds
  ]
  for name in roots do
    unless env.contains name do throwError "Missing magnetic source-identification theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticSourceIdentification).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticSourceIdentification"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved magnetic source-identification axiom {name}"
  Lean.logInfo m!"Magnetic source-identification public roots: {roots.size}"
  Lean.logInfo m!"Magnetic source-identification compiled declarations: {names.length}"
  Lean.logInfo m!"Magnetic source-identification transitive axioms: {state.axioms.toList}"
