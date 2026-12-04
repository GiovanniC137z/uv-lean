import UV.CompletionRootMagneticSpinTrace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exact norm-generator identification for the actual five-component
heat semigroup. Finite matrix differentiation is proved entry by entry;
the unbounded scalar generator is the previously constructed full
magnetic differential graph. Both directions of the domain statement
are retained, using the inverse finite spin evolution for the converse.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open UV.RootMagnetic UV.RootMagneticLandauTransform UV.RootMagneticSpatialGraph
open UV.RootMagneticHeatSemigroup UV.RootMagneticHeatGenerator
open UV.RootMagneticFiniteBlocks UV.RootMagneticSpinTrace

namespace UV.RootMagneticVectorGenerator

section Finite

variable {K H : Type*} [Fintype K] [DecidableEq K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def matrixAction (M : Matrix K K ℂ) : FiniteCarrier K H →L[ℂ] FiniteCarrier K H :=
  blockOperator M (ContinuousLinearMap.id ℂ H)

def scalarLift (T : H →L[ℂ] H) : FiniteCarrier K H →L[ℂ] FiniteCarrier K H :=
  blockOperator (1 : Matrix K K ℂ) T

omit [DecidableEq K] [CompleteSpace H] in
theorem matrixAction_apply (M : Matrix K K ℂ) (f : FiniteCarrier K H) (i : K) :
    matrixAction M f i = ∑ j, M i j • f j := by
  simp only [matrixAction, blockOperator_apply, ContinuousLinearMap.id_apply]

omit [CompleteSpace H] in
theorem scalarLift_apply (T : H →L[ℂ] H) (f : FiniteCarrier K H) (i : K) :
    scalarLift T f i = T (f i) := by
  simp [scalarLift, blockOperator_apply, Matrix.one_apply]

omit [CompleteSpace H] in
theorem matrixAction_one (f : FiniteCarrier K H) : matrixAction (1 : Matrix K K ℂ) f = f := by
  rw [matrixAction, blockOperator_one_id, ContinuousLinearMap.id_apply]

omit [DecidableEq K] [CompleteSpace H] in
theorem matrixAction_sub (M N : Matrix K K ℂ) (f : FiniteCarrier K H) :
    matrixAction (M - N) f = matrixAction M f - matrixAction N f := by
  ext i
  simp [matrixAction_apply, sub_smul, Finset.sum_sub_distrib]

omit [DecidableEq K] [CompleteSpace H] in
theorem matrixAction_smul (c : ℂ) (M : Matrix K K ℂ) (f : FiniteCarrier K H) :
    matrixAction (c • M) f = c • matrixAction M f := by
  ext i
  simp [matrixAction_apply, Finset.smul_sum, smul_smul]

omit [DecidableEq K] [CompleteSpace H] in
theorem matrixAction_neg (M : Matrix K K ℂ) (f : FiniteCarrier K H) :
    matrixAction (-M) f = -matrixAction M f := by
  ext i
  simp [matrixAction_apply, Finset.sum_neg_distrib]

omit [CompleteSpace H] in
theorem matrixAction_scalarLift (M : Matrix K K ℂ) (T : H →L[ℂ] H)
    (f : FiniteCarrier K H) : matrixAction M (scalarLift T f) = blockOperator M T f := by
  change ((blockOperator M (ContinuousLinearMap.id ℂ H)).comp
    (blockOperator (1 : Matrix K K ℂ) T)) f = _
  rw [blockOperator_comp, mul_one, ContinuousLinearMap.id_comp]

omit [Fintype K] [DecidableEq K] [CompleteSpace H] in
theorem finite_tendsto_iff {X : Type*} {l : Filter X}
    {F : X → FiniteCarrier K H} {f : FiniteCarrier K H} :
    Tendsto F l (𝓝 f) ↔ ∀ i, Tendsto (fun x => F x i) l (𝓝 (f i)) := by
  constructor
  · intro h i
    exact ((PiLp.proj 2 (fun _ : K => H) i : FiniteCarrier K H →L[ℂ] H).continuous.tendsto f).comp h
  · intro h
    have hp : Tendsto (fun x => fun i => F x i) l (𝓝 (fun i => f i)) :=
      tendsto_pi_nhds.mpr h
    exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : K => H)).symm.continuous.tendsto _).comp hp

omit [DecidableEq K] [CompleteSpace H] in
theorem matrixAction_tendsto {X : Type*} {l : Filter X}
    {M : X → Matrix K K ℂ} {N : Matrix K K ℂ}
    {F : X → FiniteCarrier K H} {f : FiniteCarrier K H}
    (hM : ∀ i j, Tendsto (fun x => M x i j) l (𝓝 (N i j)))
    (hF : Tendsto F l (𝓝 f)) :
    Tendsto (fun x => matrixAction (M x) (F x)) l (𝓝 (matrixAction N f)) := by
  apply finite_tendsto_iff.mpr
  intro i
  simp only [matrixAction_apply]
  exact tendsto_finset_sum Finset.univ
    (fun j _ => (hM i j).smul (finite_tendsto_iff.mp hF j))

omit [CompleteSpace H] in
theorem matrix_product_quotient (M : Matrix K K ℂ) (f g : FiniteCarrier K H) (t : ℝ) :
    (t : ℂ)⁻¹ • (matrixAction M g - f) =
      matrixAction M ((t : ℂ)⁻¹ • (g - f)) +
        matrixAction ((t : ℂ)⁻¹ • (M - 1)) f := by
  rw [matrixAction_smul, matrixAction_sub, matrixAction_one, map_smul, map_sub]
  module

omit [CompleteSpace H] in
theorem matrix_right_product_derivative (M : ℝ → Matrix K K ℂ) (N : Matrix K K ℂ)
    (F : ℝ → FiniteCarrier K H) (f g : FiniteCarrier K H)
    (hM : ∀ i j, Tendsto (fun t => M t i j) (𝓝[>] 0) (𝓝 ((1 : Matrix K K ℂ) i j)))
    (hD : ∀ i j, Tendsto (fun t : ℝ => ((t : ℂ)⁻¹ • (M t - 1)) i j)
      (𝓝[>] 0) (𝓝 (N i j)))
    (hF : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (F t - f)) (𝓝[>] 0) (𝓝 g)) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (matrixAction (M t) (F t) - f))
      (𝓝[>] 0) (𝓝 (g + matrixAction N f)) := by
  have h := (matrixAction_tendsto hM hF).add
    (matrixAction_tendsto hD (tendsto_const_nhds (x := f)))
  rw [matrixAction_one] at h
  exact h.congr (fun t => (matrix_product_quotient (M t) f (F t) t).symm)

end Finite

private def circularUnit : (Matrix RootPolarization RootPolarization ℂ)ˣ :=
  ⟨rootCircularBasis, rootCircularBasis.conjTranspose,
    rootCircularBasis_unitary.2, rootCircularBasis_unitary.1⟩

theorem rootCartanSpin_decomposition (b : ℝ) :
    rootCircularBasis * Matrix.diagonal (rootSpinShifts b) *
      rootCircularBasis.conjTranspose = rootCartanSpin b := by
  rw [← rootCartanSpin_eigenframe, Matrix.mul_assoc, rootCircularBasis_unitary.2, mul_one]

theorem spinHeatMatrix_eigenframe (b t : ℝ) :
    spinHeatMatrix b t = rootCircularBasis *
      Matrix.diagonal (fun k => Complex.exp (-(t : ℂ) * rootSpinShifts b k)) *
        rootCircularBasis.conjTranspose := by
  have hc : -(t : ℂ) • rootCartanSpin b =
      (circularUnit : Matrix RootPolarization RootPolarization ℂ) *
        Matrix.diagonal (fun k => -(t : ℂ) * rootSpinShifts b k) *
          (↑circularUnit⁻¹ : Matrix RootPolarization RootPolarization ℂ) := by
    rw [← rootCartanSpin_decomposition, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.diagonal_smul]
    rfl
  rw [spinHeatMatrix, hc, Matrix.exp_units_conj, Matrix.exp_diagonal]
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rfl

theorem spinHeatMatrix_apply (b t : ℝ) (i j : RootPolarization) :
    spinHeatMatrix b t i j = ∑ k,
      rootCircularBasis i k * Complex.exp (-(t : ℂ) * rootSpinShifts b k) *
        conj (rootCircularBasis j k) := by
  rw [spinHeatMatrix_eigenframe, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, starRingEnd_apply]

theorem spinHeatMatrix_derivative_zero (b : ℝ) (i j : RootPolarization) :
    HasDerivAt (fun t : ℝ => spinHeatMatrix b t i j) (-(rootCartanSpin b i j)) 0 := by
  have hEntry (k : RootPolarization) :
      HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * rootSpinShifts b k))
        (-(rootSpinShifts b k)) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).neg.mul_const (rootSpinShifts b k)).cexp
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    ((hEntry k).const_mul (rootCircularBasis i k)).mul_const (conj (rootCircularBasis j k)))
  have hv : (∑ k, rootCircularBasis i k * (-(rootSpinShifts b k)) *
      conj (rootCircularBasis j k)) = -(rootCartanSpin b i j) := by
    rw [← rootCartanSpin_decomposition, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, starRingEnd_apply]
    simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
  simpa only [← spinHeatMatrix_apply, hv] using h

theorem spinHeatMatrix_inverse (b t : ℝ) :
    spinHeatMatrix b (-t) * spinHeatMatrix b t = 1 := by
  rw [← spinHeatMatrix_add, neg_add_cancel, spinHeatMatrix_zero]

private theorem spin_matrix_limits (b : ℝ) (sgn : ℝ) :
    (∀ i j, Tendsto (fun t => spinHeatMatrix b (sgn * t) i j)
      (𝓝[>] 0) (𝓝 ((1 : Matrix RootPolarization RootPolarization ℂ) i j))) ∧
    (∀ i j, Tendsto (fun t : ℝ => ((t : ℂ)⁻¹ • (spinHeatMatrix b (sgn * t) - 1)) i j)
      (𝓝[>] 0) (𝓝 ((-(sgn : ℂ) • rootCartanSpin b) i j))) := by
  have hd (i j : RootPolarization) :
      HasDerivAt (fun t : ℝ => spinHeatMatrix b (sgn * t) i j)
        ((sgn : ℂ) * (-(rootCartanSpin b i j))) 0 := by
    simpa only [Function.comp_def, id_eq, mul_zero, mul_one, one_mul, smul_eq_mul, Complex.real_smul] using
      (spinHeatMatrix_derivative_zero b i j).scomp_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).const_mul sgn) (by simp)
  constructor
  · intro i j
    simpa only [mul_zero, spinHeatMatrix_zero] using
      (hd i j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · intro i j
    have h := (hd i j).tendsto_slope_zero_right
    simpa only [zero_add, mul_zero, spinHeatMatrix_zero, Complex.real_smul,
      Complex.ofReal_inv, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      mul_neg, neg_mul] using h

set_option maxHeartbeats 1200000 in
/-- Full maximal vector-generator criterion, with no assumed domain.
The bounded spin correction is subtracted before testing each component
against the already identified complete scalar differential graph. -/
theorem vectorHeat_generator_iff {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (f g : FiniteCarrier RootPolarization SpatialCarrier) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (vectorHeat hb v (positiveTime t) f - f))
      (𝓝[>] 0) (𝓝 (-g)) ↔
        ∀ i, (f i, g i - matrixAction (rootCartanSpin b) f i) ∈
          (spatialSpectralOperator hb v).graph := by
  let S := matrixAction (rootCartanSpin b) (H := SpatialCarrier)
  let F : ℝ → FiniteCarrier RootPolarization SpatialCarrier :=
    fun t => scalarLift (spatialHeat hb v (positiveTime t)) f
  have hpos := self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ))
  constructor
  · intro hV
    have hm := spin_matrix_limits b (-1)
    have h := matrix_right_product_derivative (fun t => spinHeatMatrix b (-1 * t))
      (rootCartanSpin b) (fun t => vectorHeat hb v (positiveTime t) f) f (-g)
      (by simpa only [neg_one_mul] using hm.1)
      (by simpa using hm.2) hV
    have hlim : -g + S f = -(g - S f) := by module
    change Tendsto _ _ (𝓝 (-g + S f)) at h
    rw [hlim] at h
    have hF : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (F t - f))
        (𝓝[>] 0) (𝓝 (-(g - S f))) := by
      apply h.congr'
      filter_upwards [hpos] with t ht
      congr 1
      apply congrArg (fun y => y - f)
      change matrixAction (spinHeatMatrix b (-1 * t))
        (blockOperator (spinHeatMatrix b (max t 0))
          (spatialHeat hb v (positiveTime t)) f) = F t
      rw [max_eq_left ht.le, neg_one_mul]
      change ((blockOperator (spinHeatMatrix b (-t)) (ContinuousLinearMap.id ℂ SpatialCarrier)).comp
        (blockOperator (spinHeatMatrix b t) (spatialHeat hb v (positiveTime t)))) f = F t
      rw [blockOperator_comp, spinHeatMatrix_inverse, ContinuousLinearMap.id_comp]
      rfl
    intro i
    apply (spatialHeat_generator_iff hb v (f i) (g i - S f i)).mp
    simpa only [F, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, scalarLift_apply] using finite_tendsto_iff.mp hF i
  · intro hgraph
    have hF : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (F t - f))
        (𝓝[>] 0) (𝓝 (-(g - S f))) := by
      apply finite_tendsto_iff.mpr
      intro i
      simpa only [F, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, scalarLift_apply] using
        (spatialHeat_generator_iff hb v (f i) (g i - S f i)).mpr (hgraph i)
    have hm := spin_matrix_limits b 1
    have h := matrix_right_product_derivative (fun t => spinHeatMatrix b (1 * t))
      (-rootCartanSpin b) F f (-(g - S f))
      (by simpa only [one_mul] using hm.1) (by simpa using hm.2) hF
    have hlim : -(g - S f) + matrixAction (-rootCartanSpin b) f = -g := by
      rw [matrixAction_neg]
      change -(g - S f) + -(S f) = -g
      module
    rw [hlim] at h
    apply h.congr'
    filter_upwards [hpos] with t ht
    congr 1
    apply congrArg (fun y => y - f)
    dsimp only [F]
    rw [one_mul, matrixAction_scalarLift]
    change blockOperator (spinHeatMatrix b t) (spatialHeat hb v (positiveTime t)) f =
      blockOperator (spinHeatMatrix b (max t 0)) (spatialHeat hb v (positiveTime t)) f
    rw [max_eq_left ht.le]

end UV.RootMagneticVectorGenerator

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the actual vector generator audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticVectorGenerator.matrixAction_apply,
    `UV.RootMagneticVectorGenerator.scalarLift_apply,
    `UV.RootMagneticVectorGenerator.matrixAction_one,
    `UV.RootMagneticVectorGenerator.matrixAction_sub,
    `UV.RootMagneticVectorGenerator.matrixAction_smul,
    `UV.RootMagneticVectorGenerator.matrixAction_neg,
    `UV.RootMagneticVectorGenerator.matrixAction_scalarLift,
    `UV.RootMagneticVectorGenerator.finite_tendsto_iff,
    `UV.RootMagneticVectorGenerator.matrixAction_tendsto,
    `UV.RootMagneticVectorGenerator.matrix_product_quotient,
    `UV.RootMagneticVectorGenerator.matrix_right_product_derivative,
    `UV.RootMagneticVectorGenerator.rootCartanSpin_decomposition,
    `UV.RootMagneticVectorGenerator.spinHeatMatrix_eigenframe,
    `UV.RootMagneticVectorGenerator.spinHeatMatrix_apply,
    `UV.RootMagneticVectorGenerator.spinHeatMatrix_derivative_zero,
    `UV.RootMagneticVectorGenerator.spinHeatMatrix_inverse,
    `UV.RootMagneticVectorGenerator.vectorHeat_generator_iff
  ]
  for name in roots do
    unless env.contains name do throwError "Missing actual vector generator theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticVectorGenerator).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticVectorGenerator"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved actual vector generator axiom {name}"
  Lean.logInfo m!"Actual vector generator public roots: {roots.size}"
  Lean.logInfo m!"Actual vector generator compiled declarations: {names.length}"
  Lean.logInfo m!"Actual vector generator transitive axioms: {state.axioms.toList}"
