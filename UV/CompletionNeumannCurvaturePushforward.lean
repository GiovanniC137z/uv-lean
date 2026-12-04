import UV.CompletionNeumannMeshRegulator
import Lean.Util.CollectAxioms

/-! The finite local Grassmann curvature is evaluated on the actual
geometric Neumann regulator. The inverse-readout and invertibility
premises of its parent theorem are both discharged by the mesh proof. -/

noncomputable section
open Matrix Set Filter Real
open scoped Topology BigOperators

namespace UV.ExpandedFredholm

def maxwellNeumannBerezin (m : ℝ) {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ) (n : ℕ) : ℂ :=
  SectorPlane.orderedBerezinIntegral
    (Fintype.card (MaxwellArrowCarrier s (NeumannDiagonalIndex s hL n) × Fin 4))
    (DiracArrow.ownerReindex
      (Fintype.equivFin (MaxwellArrowCarrier s (NeumannDiagonalIndex s hL n) × Fin 4)).symm
      (IsNilpotent.exp (-maxwellLocalArrowCurvature m L x s e
        (neumannDiagonalH s hL n) (neumannDiagonalJ s hL n) (neumannDiagonalC s hL n))))

def maxwellNeumannRelativeBerezin (m : ℝ) {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ) (n : ℕ) : ℂ :=
  maxwellNeumannBerezin m hL x s e n / maxwellNeumannBerezin m hL x s 0 n

theorem maxwell_neumann_curvature_pushforward {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ) :
    Tendsto (maxwellNeumannRelativeBerezin m hL x s e) atTop
      (𝓝 (maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) (e : ℂ))) := by
  exact maxwell_local_arrow_normal_pushforward atTop (NeumannDiagonalIndex s hL)
    hm hL x s e (neumannDiagonalH s hL) (neumannDiagonalJ s hL) (neumannDiagonalC s hL)
    (neumann_diagonal_spin_determinant_isUnit s hL)
    (neumann_diagonal_spin_readout_tendsto s hL)

theorem maxwell_neumann_spacing_and_readout {L : ℝ} (hL : 0 < L)
    (s : Finset MaxwellMomentum) :
    Tendsto (neumannFarBoundary L) atTop atTop ∧
    Tendsto (neumannDiagonalSpacing s hL) atTop (𝓝 0) ∧
    (∀ n, 0 < neumannDiagonalSpacing s hL n) ∧
    (∀ n, IsUnit (scalarSpinMatrix (neumannDiagonalH s hL n)).det) ∧
    Tendsto (fun n => scalarSpinMatrix (neumannDiagonalC s hL n) *
        (scalarSpinMatrix (neumannDiagonalH s hL n))⁻¹ *
        scalarSpinMatrix (neumannDiagonalJ s hL n)) atTop (𝓝 (maxwellParentPoisson L s)) :=
  ⟨neumann_far_boundary_tendsto L, neumann_diagonal_spacing_tendsto s hL,
    neumann_diagonal_spacing_positive s hL,
    neumann_diagonal_spin_determinant_isUnit s hL,
    neumann_diagonal_spin_readout_tendsto s hL⟩

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Neumann curvature pushforward audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_neumann_curvature_pushforward,
    `UV.ExpandedFredholm.maxwell_neumann_spacing_and_readout]
  for name in roots do
    unless env.contains name do throwError "Missing Neumann curvature pushforward root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Neumann curvature pushforward axiom {dependency}"
  Lean.logInfo m!"Neumann curvature pushforward roots passed: {roots.size}"
  Lean.logInfo m!"Neumann curvature pushforward namespace audit passed: {names.length}"
  Lean.logInfo m!"Neumann curvature pushforward transitive axioms: {state.axioms.toList}"
