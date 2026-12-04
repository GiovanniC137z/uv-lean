import UV.CompletionNormalSpinCutoff
import UV.CompletionNormalSpinHeat
import Lean.Util.CollectAxioms

/-! Identification of the literal repulsive-spin Friedrichs realization.

Every original smooth test has the exact differential energy and its
constructed spectral form coordinate. Actual Green eigenmodes are
limits of those test vectors and energies. The spectral cross term
upgrades this to full form-graph convergence. The represented weak
operator of that closure is exactly the inverse on the actual range of
the explicit Green kernel, already proved self-adjoint and Dirichlet.
-/

noncomputable section
open Set Filter MeasureTheory
open UV.CollarEigenmode (RealRadialL2)
open UV.ExpandedRadialOperator (radialTests radialTestEmbedding)
open scoped Topology InnerProductSpace

namespace UV.NormalSpin

theorem original_test_form_lift {ι : Type*} {ν : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (hEig : ∀ i, greenOperator hν (b i) = e i • b i) (u : radialTests) :
    ∃ w : RealRadialL2,
      (radialTestEmbedding u, w) ∈ UV.PositiveInverseForm.formGraph b e ∧
      ‖w‖ ^ 2 = radialEnergy ν u := by
  have he (i : ι) : 0 < e i :=
    greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (hEig i)
  obtain ⟨w, hw, hnorm⟩ := UV.PositiveInverseForm.inverse_form_lift
    (greenOperator hν) (greenOperator_injective hν) (greenOperator_symmetric hν)
    b e he hEig ⟨radialTestEmbedding u,
      radialOperator_test_mem hν u u.property.1 u.property.2⟩
  refine ⟨w, hw, hnorm.trans ?_⟩
  exact radialOperator_test_energy hν u u.property.1 u.property.2

/-- Full original-core closure, including the form coordinate. The
endpoint approximation is derived from the actual Green kernel. -/
theorem spin_friedrichs_form_closure {ι : Type*} {ν : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (hEig : ∀ i, greenOperator hν (b i) = e i • b i) :
    (UV.PositiveInverseForm.testPairs b e radialTestEmbedding).topologicalClosure =
      UV.PositiveInverseForm.formGraph b e := by
  have he (i : ι) : 0 < e i :=
    greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (hEig i)
  apply UV.PositiveInverseForm.form_core_of_energy_approximation b e he
    radialTestEmbedding (fun u => radialEnergy ν u) (original_test_form_lift hν b e hEig)
  intro i
  simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one, spinEnergyPairs] using
    greenOperator_eigenmode_energy_pair_in_closure hν (he i).ne' (b i) (hEig i)

/-- The closure's represented operator is the actual self-adjoint
Dirichlet inverse. The universal test ranges over the entire closed
form domain; neither a weak identity nor a core assumption is input. -/
theorem spin_original_form_representation {ι : Type*} {ν : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (hEig : ∀ i, greenOperator hν (b i) = e i • b i) (u f : RealRadialL2) :
    (∃ w : RealRadialL2,
      (u, w) ∈ (UV.PositiveInverseForm.testPairs b e radialTestEmbedding).topologicalClosure ∧
      ∀ x z : RealRadialL2,
        (x, z) ∈ (UV.PositiveInverseForm.testPairs b e radialTestEmbedding).topologicalClosure →
          ⟪w, z⟫_ℝ = ⟪f, x⟫_ℝ) ↔ (u, f) ∈ (radialOperator hν).graph := by
  rw [spin_friedrichs_form_closure hν b e hEig]
  rw [UV.PositiveInverseForm.green_weak_iff (greenOperator hν)
    (greenOperator_injective hν) (greenOperator_symmetric hν) b e
    (fun i => greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (hEig i)) hEig]
  change u = greenOperator hν f ↔
    (u, f) ∈ (UV.ExpandedRadialOperator.inverseOperator (greenOperator hν)
      (greenOperator_injective hν)).graph
  rw [UV.ExpandedRadialOperator.mem_inverse_graph_iff]
  exact eq_comm

/-- Existence of the spectral coordinates and original-core equality
for the constructed spin operator; the basis is not a source premise. -/
theorem spin_friedrichs_construction {ν : ℝ} (hν : 0 < ν) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ),
      (∀ i, greenOperator hν (b i) = e i • b i) ∧ (∀ i, 0 < e i) ∧
      (UV.PositiveInverseForm.testPairs b e radialTestEmbedding).topologicalClosure =
        UV.PositiveInverseForm.formGraph b e := by
  obtain ⟨ι, b, e, he⟩ := greenOperator_eigenbasis hν
  exact ⟨ι, b, e, he,
    fun i => greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i),
    spin_friedrichs_form_closure hν b e he⟩

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin Friedrichs audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.original_test_form_lift,
    `UV.NormalSpin.spin_friedrichs_form_closure,
    `UV.NormalSpin.spin_original_form_representation,
    `UV.NormalSpin.spin_friedrichs_construction]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin Friedrichs root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin Friedrichs axiom {dependency}"
  Lean.logInfo m!"Normal spin Friedrichs roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin Friedrichs namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin Friedrichs transitive axioms: {state.axioms.toList}"
