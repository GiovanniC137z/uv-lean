import UV.CompletionRootMagneticFreeGraph
import UV.ContinueGaugeRootHessian

/-! Concrete covariant derivatives on the actual four-dimensional
Schwartz test space in Landau gauge. The L² pairing, integration by
parts, commutator curvature and normal mass are derived here. The
constant background curvature is a pointwise coefficient, not a
purported globally square-integrable background vector.
-/

noncomputable section
open scoped SchwartzMap
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ContDiff
open UV.RootMagneticPhysicalFourier UV.RootMagneticDifferentialCore
open UV.RootMagneticFreeGraph

namespace UV.RootMagneticCovariantSchwartz

def testEmbedding : 𝓢(FourSpace, ℂ) →ₗ[ℂ] FreeCarrier :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure FourSpace)).toLinearMap

theorem testEmbedding_ae (f : 𝓢(FourSpace, ℂ)) :
    ⇑(testEmbedding f) =ᵐ[volume] f := f.coeFn_toLp 2 volume

theorem testEmbedding_inner (f g : 𝓢(FourSpace, ℂ)) :
    ⟪testEmbedding f, testEmbedding g⟫_ℂ = ∫ x, conj (f x) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testEmbedding_ae f, testEmbedding_ae g] with x hf hg
  rw [hf, hg, RCLike.inner_apply]
  ring

theorem testEmbedding_fourier_inner (f g : 𝓢(FourSpace, ℂ)) :
    ⟪testEmbedding f, testEmbedding g⟫_ℂ =
      ∫ k, conj (physicalFourierIntegral f k) * physicalFourierIntegral g k
        ∂physicalMomentumMeasure FourSpace := by
  rw [← (physicalFourier (V := FourSpace)).inner_map_map, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [physicalFourier_schwartz_ae f, physicalFourier_schwartz_ae g]
    with k hf hg
  change ⟪physicalFourier (f.toLp 2 volume) k, physicalFourier (g.toLp 2 volume) k⟫_ℂ = _
  rw [hf, hg, RCLike.inner_apply]
  ring

theorem physicalFourierIntegral_injective :
    Function.Injective (fun f : 𝓢(FourSpace, ℂ) => physicalFourierIntegral f) := by
  intro f g h
  apply SchwartzMap.injective_toLp 2 (volume : Measure FourSpace)
  apply (physicalFourier (V := FourSpace)).injective
  apply Lp.ext
  filter_upwards [physicalFourier_schwartz_ae f, physicalFourier_schwartz_ae g]
    with k hf hg
  rw [hf, hg]
  exact congrFun h k

theorem partial_skew (j : Fin 4) (f g : 𝓢(FourSpace, ℂ)) :
    ⟪testEmbedding (freePartial j f), testEmbedding g⟫_ℂ =
      -⟪testEmbedding f, testEmbedding (freePartial j g)⟫_ℂ := by
  rw [testEmbedding_fourier_inner, testEmbedding_fourier_inner, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with k
  simp only [freePartial, physicalFourier_pderiv, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  ring

theorem partial_commute (i j : Fin 4) (f : 𝓢(FourSpace, ℂ)) :
    freePartial i (freePartial j f) = freePartial j (freePartial i f) := by
  apply physicalFourierIntegral_injective
  funext k
  simp only [freePartial, physicalFourier_pderiv]
  ring

def coordinate (j : Fin 4) : FourSpace →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 4 => ℝ) j)

def coordinateMultiplier (j : Fin 4) : 𝓢(FourSpace, ℂ) →L[ℂ] 𝓢(FourSpace, ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (coordinate j).hasTemperateGrowth

theorem coordinateMultiplier_apply (j : Fin 4) (f : 𝓢(FourSpace, ℂ)) (x : FourSpace) :
    coordinateMultiplier j f x = f x * (x j : ℂ) := rfl

theorem coordinate_symmetric (j : Fin 4) (f g : 𝓢(FourSpace, ℂ)) :
    ⟪testEmbedding (coordinateMultiplier j f), testEmbedding g⟫_ℂ =
      ⟪testEmbedding f, testEmbedding (coordinateMultiplier j g)⟫_ℂ := by
  rw [testEmbedding_inner, testEmbedding_inner]
  apply integral_congr_ae
  filter_upwards with x
  rw [coordinateMultiplier_apply, coordinateMultiplier_apply, map_mul, Complex.conj_ofReal]
  ring

theorem partial_coordinate (i j : Fin 4) (f : 𝓢(FourSpace, ℂ)) :
    freePartial i (coordinateMultiplier j f) =
      coordinateMultiplier j (freePartial i f) + (if i = j then (1 : ℂ) else 0) • f := by
  ext x
  change fderiv ℝ (fun y => f y * coordinate j y) x (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_mul (f.differentiable x) (coordinate j).differentiableAt,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.fderiv]
  by_cases hij : i = j
  · subst j
    simp [coordinate, coordinateMultiplier_apply, freePartial]
    ring
  · simp [coordinate, coordinateMultiplier_apply, freePartial, hij, Ne.symm hij]
    ring

/-- Spatial directions 0--3 and the r-independent normal covariant
derivative i*v. The magnetic potential is A_1=b*x_0. -/
def covariantDerivative (b v : ℝ) : Fin 5 →
    𝓢(FourSpace, ℂ) →L[ℂ] 𝓢(FourSpace, ℂ) :=
  ![freePartial 0, freePartial 1 + (Complex.I * (b : ℂ)) • coordinateMultiplier 0,
    freePartial 2, freePartial 3,
    (Complex.I * (v : ℂ)) • ContinuousLinearMap.id ℂ _]

def curvatureCoefficient (b : ℝ) (i j : Fin 5) : ℝ :=
  if i = 0 ∧ j = 1 then b else if i = 1 ∧ j = 0 then -b else 0

theorem covariantDerivative_skew (b v : ℝ) (i : Fin 5) (f g : 𝓢(FourSpace, ℂ)) :
    ⟪testEmbedding (covariantDerivative b v i f), testEmbedding g⟫_ℂ =
      -⟪testEmbedding f, testEmbedding (covariantDerivative b v i g)⟫_ℂ := by
  fin_cases i <;>
    simp [covariantDerivative, map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, partial_skew, coordinate_symmetric]
  ring

theorem covariantDerivative_commutator (b v : ℝ) (i j : Fin 5)
    (f : 𝓢(FourSpace, ℂ)) :
    covariantDerivative b v i (covariantDerivative b v j f) -
      covariantDerivative b v j (covariantDerivative b v i f) =
        (Complex.I * (curvatureCoefficient b i j : ℂ)) • f := by
  have h01 := partial_commute 0 1 f
  have h02 := partial_commute 0 2 f
  have h03 := partial_commute 0 3 f
  have h12 := partial_commute 1 2 f
  have h13 := partial_commute 1 3 f
  have h23 := partial_commute 2 3 f
  have hx0 := partial_coordinate 0 0 f
  have hx1 := partial_coordinate 1 0 f
  have hx2 := partial_coordinate 2 0 f
  have hx3 := partial_coordinate 3 0 f
  fin_cases i <;> fin_cases j <;>
    simp [covariantDerivative, curvatureCoefficient, map_add, map_smul,
      hx0, hx1, hx2, hx3, h01, h02, h03, h12, h13, h23] <;> module

def magneticTestScalar (b v : ℝ) (f : 𝓢(FourSpace, ℂ)) : 𝓢(FourSpace, ℂ) :=
  -(∑ i : Fin 5, covariantDerivative b v i (covariantDerivative b v i f))

theorem magneticTestScalar_formula (b v : ℝ) (f : 𝓢(FourSpace, ℂ)) :
    magneticTestScalar b v f = freeSchwartzDifferential v f +
      (-(2 * Complex.I * (b : ℂ))) • coordinateMultiplier 0 (freePartial 1 f) +
      ((b ^ 2 : ℝ) : ℂ) • coordinateMultiplier 0 (coordinateMultiplier 0 f) := by
  have hx := partial_coordinate 1 0 f
  have hbb : (Complex.I * (b : ℂ)) * (Complex.I * (b : ℂ)) = -((b ^ 2 : ℝ) : ℂ) := by
    calc
      _ = Complex.I ^ 2 * (b : ℂ) ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  have hvv : (Complex.I * (v : ℂ)) * (Complex.I * (v : ℂ)) = -((v ^ 2 : ℝ) : ℂ) := by
    calc
      _ = Complex.I ^ 2 * (v : ℂ) ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  simp only [magneticTestScalar, covariantDerivative, freeSchwartzDifferential,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, hx]
  simp only [smul_smul, hvv]
  norm_num at hx ⊢
  push_cast
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

/-- The concrete test carrier has the actual L² norm and inner product.
It need not be complete; only the test-domain Hessian identity uses it. -/
abbrev CovariantTest := LinearMap.range testEmbedding

instance covariantTestRealInnerProduct : InnerProductSpace ℝ CovariantTest :=
  InnerProductSpace.rclikeToReal ℂ CovariantTest

def testEquiv : 𝓢(FourSpace, ℂ) ≃ₗ[ℂ] CovariantTest :=
  LinearEquiv.ofInjective testEmbedding (SchwartzMap.injective_toLp 2 volume)

theorem testEquiv_val (f : 𝓢(FourSpace, ℂ)) : (testEquiv f).val = testEmbedding f := rfl

def testCovariantComplex (b v : ℝ) (i : Fin 5) : CovariantTest →ₗ[ℂ] CovariantTest :=
  testEquiv.toLinearMap.comp
    ((covariantDerivative b v i).toLinearMap.comp testEquiv.symm.toLinearMap)

def testCovariant (b v : ℝ) (i : Fin 5) : CovariantTest →ₗ[ℝ] CovariantTest :=
  (testCovariantComplex b v i).restrictScalars ℝ

def testCurvature (b : ℝ) (i j : Fin 5) (f : CovariantTest) : CovariantTest :=
  (Complex.I * (curvatureCoefficient b i j : ℂ)) • f

theorem testCovariant_equiv (b v : ℝ) (i : Fin 5) (f : 𝓢(FourSpace, ℂ)) :
    testCovariant b v i (testEquiv f) = testEquiv (covariantDerivative b v i f) := by
  simp [testCovariant, testCovariantComplex]

set_option maxHeartbeats 1000000 in
theorem testCovariant_skew (b v : ℝ) (i : Fin 5) (f g : CovariantTest) :
    ⟪testCovariant b v i f, g⟫_ℝ = -⟪f, testCovariant b v i g⟫_ℝ := by
  obtain ⟨f, rfl⟩ := testEquiv.surjective f
  obtain ⟨g, rfl⟩ := testEquiv.surjective g
  rw [testCovariant_equiv, testCovariant_equiv]
  change (⟪testEmbedding (covariantDerivative b v i f), testEmbedding g⟫_ℂ).re =
    -(⟪testEmbedding f, testEmbedding (covariantDerivative b v i g)⟫_ℂ).re
  exact congrArg Complex.re (covariantDerivative_skew b v i f g)

theorem testCovariant_commutator (b v : ℝ) (i j : Fin 5) (f : CovariantTest) :
    testCovariant b v i (testCovariant b v j f) -
      testCovariant b v j (testCovariant b v i f) = testCurvature b i j f := by
  obtain ⟨f, rfl⟩ := testEquiv.surjective f
  simp only [testCovariant_equiv, ← map_sub, covariantDerivative_commutator, map_smul,
    testCurvature]

/-- The background-gauge Hessian identity now has actual covariant
derivatives, their derived skew pairing and their derived curvature.
The next action-density step supplies the background-subtracted action
without putting constant curvature into global L². -/
theorem concrete_feynman_hessian (b v : ℝ) (a : Fin 5 → CovariantTest) :
    UV.RootMagnetic.rootFeynmanForm (testCovariant b v) a (testCurvature b) =
      ∑ j, ⟪a j, UV.RootMagnetic.rootVectorHessian
        (testCovariant b v) (testCurvature b) a j⟫_ℝ :=
  UV.RootMagnetic.root_feynman_hessian (testCovariant b v) (testCurvature b)
    (testCovariant_skew b v) (testCovariant_commutator b v) a

end UV.RootMagneticCovariantSchwartz

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the concrete covariant Schwartz audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticCovariantSchwartz.testEmbedding_ae,
    `UV.RootMagneticCovariantSchwartz.testEmbedding_inner,
    `UV.RootMagneticCovariantSchwartz.testEmbedding_fourier_inner,
    `UV.RootMagneticCovariantSchwartz.physicalFourierIntegral_injective,
    `UV.RootMagneticCovariantSchwartz.partial_skew,
    `UV.RootMagneticCovariantSchwartz.partial_commute,
    `UV.RootMagneticCovariantSchwartz.coordinateMultiplier_apply,
    `UV.RootMagneticCovariantSchwartz.coordinate_symmetric,
    `UV.RootMagneticCovariantSchwartz.partial_coordinate,
    `UV.RootMagneticCovariantSchwartz.covariantDerivative_skew,
    `UV.RootMagneticCovariantSchwartz.covariantDerivative_commutator,
    `UV.RootMagneticCovariantSchwartz.magneticTestScalar_formula,
    `UV.RootMagneticCovariantSchwartz.testEquiv_val,
    `UV.RootMagneticCovariantSchwartz.testCovariant_equiv,
    `UV.RootMagneticCovariantSchwartz.testCovariant_skew,
    `UV.RootMagneticCovariantSchwartz.testCovariant_commutator,
    `UV.RootMagneticCovariantSchwartz.concrete_feynman_hessian
  ]
  for name in roots do
    unless env.contains name do throwError "Missing concrete covariant Schwartz theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticCovariantSchwartz).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticCovariantSchwartz"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved concrete covariant Schwartz axiom {name}"
  Lean.logInfo m!"Concrete covariant Schwartz public roots: {roots.size}"
  Lean.logInfo m!"Concrete covariant Schwartz compiled declarations: {names.length}"
  Lean.logInfo m!"Concrete covariant Schwartz transitive axioms: {state.axioms.toList}"
