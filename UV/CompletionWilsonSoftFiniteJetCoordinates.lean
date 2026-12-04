import UV.CompletionWilsonSoftQuadraticJet
import Mathlib.Algebra.BigOperators.Pi
import Lean.Util.CollectAxioms

/-! Finite coordinate expansion of the actual Wilson electric jet.

The restored trace is retained as one coordinate in addition to every
compressed Fourier-spin entry. Real and imaginary parts give an exact
finite real coordinate system. Expanding the first and second
derivatives of the same finite determinant in that basis expresses
its actual second electric derivative as a finite sum of pairs of
linear interval marks and individual quadratic contact marks.
-/

noncomputable section
open MeasureTheory Finset Filter Set Matrix
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot
private abbrev Mtorus := normalizedTorusVolume

abbrev SoftFiniteObservation (s : Finset Slot) := Unit ⊕ (s × s)
abbrev SoftFiniteCoordinate (s : Finset Slot) := SoftFiniteObservation s × Bool

def softFiniteObservation (s : Finset Slot) : SoftFiniteObservation s → TraceKernel Slot →L[ℂ] ℂ
  | .inl _ => ContinuousLinearMap.fst ℂ ℂ (HSKernel Slot)
  | .inr ij => (entryFunctional ij.1.val ij.2.val).comp
      (ContinuousLinearMap.snd ℂ ℂ (HSKernel Slot))

def softFiniteCoordinateMap (s : Finset Slot) (i : SoftFiniteCoordinate s) :
    TraceKernel Slot →L[ℝ] ℝ :=
  if i.2 then Complex.imCLM.comp ((softFiniteObservation s i.1).restrictScalars ℝ)
  else Complex.reCLM.comp ((softFiniteObservation s i.1).restrictScalars ℝ)

def softFiniteCoordinates (s : Finset Slot) (a : TraceKernel Slot) : SoftFiniteCoordinate s → ℝ :=
  fun i => softFiniteCoordinateMap s i a

def softFiniteRebuild (s : Finset Slot) (r : SoftFiniteCoordinate s → ℝ)
    (i : SoftFiniteObservation s) : ℂ :=
  (r (i, false) : ℂ) + Complex.I * (r (i, true) : ℂ)

theorem soft_finite_rebuild_coordinates (s : Finset Slot) (a : TraceKernel Slot)
    (i : SoftFiniteObservation s) :
    softFiniteRebuild s (softFiniteCoordinates s a) i = softFiniteObservation s i a := by
  apply Complex.ext <;>
    simp [softFiniteRebuild, softFiniteCoordinates, softFiniteCoordinateMap]

def softFiniteWeight (s : Finset Slot) (r : SoftFiniteCoordinate s → ℝ) : ℂ :=
  Complex.exp (softFiniteRebuild s r (.inl ())) *
    regularizedDet (fun i j : s => softFiniteRebuild s r (.inr (i, j)))

theorem soft_finite_weight_coordinates (s : Finset Slot) (a : TraceKernel Slot) :
    softFiniteWeight s (softFiniteCoordinates s a) = restoredCut s a := by
  simp only [softFiniteWeight, soft_finite_rebuild_coordinates]
  rfl

theorem soft_finite_weight_smooth (s : Finset Slot) :
    ContDiff ℝ (⊤ : ℕ∞) (softFiniteWeight s) := by
  classical
  have coord (i : SoftFiniteObservation s) :
      ContDiff ℝ (⊤ : ℕ∞) (fun r : SoftFiniteCoordinate s → ℝ => softFiniteRebuild s r i) := by
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (i,false))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (i,true))))
  have pm (S : Finset s) (f : s → (SoftFiniteCoordinate s → ℝ) → ℂ)
      (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
      ContDiff ℝ (⊤ : ℕ∞) (fun r => ∏ i ∈ S, f i r) := by
    induction S using Finset.induction_on with
    | empty => exact contDiff_const
    | insert i S hi ih => simp only [prod_insert hi]; exact (hf i).mul ih
  unfold softFiniteWeight regularizedDet
  simp only [Matrix.det_apply', Matrix.trace, Matrix.diag, Matrix.add_apply]
  apply ContDiff.mul (coord _ |>.cexp)
  apply ContDiff.mul
  · apply ContDiff.sum
    intro σ _
    apply ContDiff.mul contDiff_const
    apply pm
    exact fun i => contDiff_const.add (coord (.inr (σ i, i)))
  · apply ContDiff.cexp
    apply ContDiff.neg
    exact ContDiff.sum fun i _ => coord (.inr (i, i))

theorem soft_linear_coordinate_sum {I : Type*} [Fintype I] [DecidableEq I]
    (L : (I → ℝ) →L[ℝ] ℂ) (x : I → ℝ) :
    L x = ∑ i, x i • L (Pi.single i 1) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : I → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul L (x i) (Pi.single i 1)

theorem soft_bilinear_coordinate_sum {I : Type*} [Fintype I] [DecidableEq I]
    (B : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℂ) (x y : I → ℝ) :
    B x y = ∑ i, ∑ j, (x i * y j) • (B (Pi.single i 1) (Pi.single j 1)) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : I → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [soft_linear_coordinate_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (MulAction.mul_smul (x i) (y j) _).symm

def softFiniteFirstCoefficient (s : Finset Slot) (a : TraceKernel Slot)
    (i : SoftFiniteCoordinate s) : ℂ := by
  classical
  exact fderiv ℝ (softFiniteWeight s) (softFiniteCoordinates s a) (Pi.single i 1)

def softFiniteSecondCoefficient (s : Finset Slot) (a : TraceKernel Slot)
    (i j : SoftFiniteCoordinate s) : ℂ := by
  classical
  exact (fderiv ℝ (fderiv ℝ (softFiniteWeight s)) (softFiniteCoordinates s a)
    (Pi.single i 1)) (Pi.single j 1)

/-- Exact finite scalar coordinates of the actual nonlinear source's
second electric derivative. The coefficients are evaluated at its
field-independent zero-photon source; the marked factors are its
literal measured phase derivatives. -/
theorem soft_physical_second_coordinate_sum (m w g : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (s : Finset TorusMode) :
    let a := fun n => physicalSource m w g h mx mom n 0
    let r := fun n => softFiniteCoordinates (spinBox s) (a n)
    iteratedDeriv 2
      (fun e => sampleWeight s m w g h (fun j b x => phaseMark 0 e (X j b x))) 0 =
      (∑ i, ∑ j, (r 1 i * r 1 j) • softFiniteSecondCoefficient (spinBox s) (a 0) i j) +
        ∑ i, r 2 i • softFiniteFirstCoefficient (spinBox s) (a 0) i := by
  classical
  intro a r
  let F := fun n e => softFiniteCoordinates (spinBox s) (physicalSource m w g h mx mom n e)
  have dF (n : ℕ) (e : ℝ) : HasDerivAt (F n) (F (n + 1) e) e := by
    apply hasDerivAt_pi.mpr
    intro i
    exact (softFiniteCoordinateMap (spinBox s) i).hasFDerivAt.comp_hasDerivAt e
      ((trace_derivative m w g h mx mom n e).prodMk (charge_kernel_derivative m w g h mx mom n e))
  have eq : (fun e => sampleWeight s m w g h (fun j b x => phaseMark 0 e (X j b x))) =
      softFiniteWeight (spinBox s) ∘ F 0 := by
    rw [sample_curve_cut m w g h mx mom s]
    funext e
    exact (soft_finite_weight_coordinates (spinBox s) (physicalSource m w g h mx mom 0 e)).symm
  rw [eq, soft_second_curve_chain _ (soft_finite_weight_smooth _) F dF 0,
    soft_bilinear_coordinate_sum, soft_linear_coordinate_sum]
  rfl

/-- Every finite coefficient in the preceding formula uses the same
zero-photon evaluation point, even when the interval sample changes. -/
theorem soft_physical_second_coefficients_independent (m w g : ℝ) (h : Fin 4 → ℝ)
    {X Y : Fin 4 → Bool → Torus → ℝ}
    (mx : ∀ j b, Measurable (X j b))
    (momX : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (my : ∀ j b, Measurable (Y j b))
    (momY : ∀ j b (n : ℕ), MemLp (fun x => |Y j b x| ^ n) 2 Mtorus)
    (s : Finset Slot) :
    softFiniteFirstCoefficient s (physicalSource m w g h mx momX 0 0) =
        softFiniteFirstCoefficient s (physicalSource m w g h my momY 0 0) ∧
      softFiniteSecondCoefficient s (physicalSource m w g h mx momX 0 0) =
        softFiniteSecondCoefficient s (physicalSource m w g h my momY 0 0) := by
  rw [soft_physical_zero_source_independent m w g h mx momX my momY]
  exact ⟨rfl, rfl⟩

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson finite electric-coordinate audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_finite_rebuild_coordinates,
    `UV.WilsonSoft.soft_finite_weight_coordinates,
    `UV.WilsonSoft.soft_finite_weight_smooth,
    `UV.WilsonSoft.soft_linear_coordinate_sum,
    `UV.WilsonSoft.soft_bilinear_coordinate_sum,
    `UV.WilsonSoft.soft_physical_second_coordinate_sum,
    `UV.WilsonSoft.soft_physical_second_coefficients_independent]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson finite electric-coordinate root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson finite electric-coordinate axiom {dependency}"
  Lean.logInfo m!"Wilson finite electric-coordinate roots passed: {roots.size}"
  Lean.logInfo m!"Wilson finite electric-coordinate namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson finite electric-coordinate transitive axioms: {state.axioms.toList}"
