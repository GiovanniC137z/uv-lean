import UV.CompletionNeumannMeshAdapter
import Lean.Util.CollectAxioms

/-! An actual single sequence of finite geometric normal regulators.
The mesh is selected from its proved fixed-boundary convergence; its
spacing tends to zero while the reflecting boundary tends to infinity.
No unrestricted simultaneous mesh/boundary limit is assumed. -/

noncomputable section
open Matrix Set Filter Real
open scoped Topology BigOperators

namespace UV.ExpandedFredholm

def maxwellMeshReadoutVector (s : Finset MaxwellMomentum) {R L : ℝ}
    (hL : 0 < L) (hLR : L < R) (N : ℕ) : s → ℝ :=
  fun k => NeumannMesh.solution N (NeumannMesh.spacing R N) ‖maxwellMomentum k.val‖
    ((NeumannMesh.layer hL hLR N).val + 1)

def maxwellContinuumReadoutVector (s : Finset MaxwellMomentum) (R L : ℝ) : s → ℝ :=
  fun k => NeumannMesh.continuumReadout R L ‖maxwellMomentum k.val‖

theorem maxwell_mesh_vector_tendsto (s : Finset MaxwellMomentum) {R L : ℝ}
    (hL : 0 < L) (hLR : L < R) :
    Tendsto (maxwellMeshReadoutVector s hL hLR) atTop
      (𝓝 (maxwellContinuumReadoutVector s R L)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  exact NeumannMesh.mesh_readout_tendsto hL hLR ‖maxwellMomentum k.val‖

theorem maxwell_continuum_vector_tendsto (s : Finset MaxwellMomentum) (L : ℝ) :
    Tendsto (fun R => maxwellContinuumReadoutVector s R L) atTop
      (𝓝 (fun k : s => maxwellPoisson L k.val)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  simpa only [maxwellContinuumReadoutVector, maxwellPoisson, neg_mul] using
    NeumannMesh.continuumReadout_tendsto L (norm_nonneg (maxwellMomentum k.val))

def neumannFarBoundary (L : ℝ) (n : ℕ) : ℝ := L + ((n : ℝ) + 1)

theorem neumann_far_boundary_gt (L : ℝ) (n : ℕ) : L < neumannFarBoundary L n := by
  unfold neumannFarBoundary
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem neumann_far_boundary_tendsto (L : ℝ) :
    Tendsto (neumannFarBoundary L) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact tendsto_atTop_add_const_left atTop L h

def neumannMeshTolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem neumann_mesh_tolerance_positive (n : ℕ) : 0 < neumannMeshTolerance n := by
  unfold neumannMeshTolerance
  positivity

theorem neumann_mesh_tolerance_tendsto :
    Tendsto neumannMeshTolerance atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

theorem neumann_diagonal_mesh_exists (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) :
    ∃ N : ℕ,
      ‖maxwellMeshReadoutVector s hL (neumann_far_boundary_gt L n) N -
          maxwellContinuumReadoutVector s (neumannFarBoundary L n) L‖ ≤
        neumannMeshTolerance n ∧
      NeumannMesh.spacing (neumannFarBoundary L n) N ≤ neumannMeshTolerance n ∧ n ≤ N := by
  have he : ∀ᶠ N in atTop,
      ‖maxwellMeshReadoutVector s hL (neumann_far_boundary_gt L n) N -
          maxwellContinuumReadoutVector s (neumannFarBoundary L n) L‖ <
        neumannMeshTolerance n :=
    (tendsto_order.mp (tendsto_iff_norm_sub_tendsto_zero.mp
      (maxwell_mesh_vector_tendsto s hL (neumann_far_boundary_gt L n)))).2
      _ (neumann_mesh_tolerance_positive n)
  have ha : ∀ᶠ N in atTop,
      NeumannMesh.spacing (neumannFarBoundary L n) N < neumannMeshTolerance n :=
    (tendsto_order.mp (NeumannMesh.spacing_tendsto (neumannFarBoundary L n))).2
      _ (neumann_mesh_tolerance_positive n)
  obtain ⟨N, hN⟩ := (he.and (ha.and (eventually_ge_atTop n))).exists
  exact ⟨N, hN.1.le, hN.2.1.le, hN.2.2⟩

def neumannDiagonalMesh (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) : ℕ :=
  Classical.choose (neumann_diagonal_mesh_exists s hL n)

theorem neumann_diagonal_mesh_spec (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) :
    ‖maxwellMeshReadoutVector s hL (neumann_far_boundary_gt L n)
          (neumannDiagonalMesh s hL n) -
        maxwellContinuumReadoutVector s (neumannFarBoundary L n) L‖ ≤
      neumannMeshTolerance n ∧
    NeumannMesh.spacing (neumannFarBoundary L n) (neumannDiagonalMesh s hL n) ≤
      neumannMeshTolerance n ∧ n ≤ neumannDiagonalMesh s hL n :=
  Classical.choose_spec (neumann_diagonal_mesh_exists s hL n)

def neumannDiagonalSpacing (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) : ℝ :=
  NeumannMesh.spacing (neumannFarBoundary L n) (neumannDiagonalMesh s hL n)

theorem neumann_diagonal_spacing_positive (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) : 0 < neumannDiagonalSpacing s hL n :=
  NeumannMesh.spacing_positive (hL.trans (neumann_far_boundary_gt L n)) _

theorem neumann_diagonal_spacing_tendsto (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) : Tendsto (neumannDiagonalSpacing s hL) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    neumann_mesh_tolerance_tendsto
    (fun n => (neumann_diagonal_spacing_positive s hL n).le)
    (fun n => (neumann_diagonal_mesh_spec s hL n).2.1)

theorem neumann_diagonal_vector_tendsto (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) :
    Tendsto (fun n => maxwellMeshReadoutVector s hL (neumann_far_boundary_gt L n)
        (neumannDiagonalMesh s hL n)) atTop (𝓝 (fun k : s => maxwellPoisson L k.val)) := by
  have he : Tendsto (fun n =>
      ‖maxwellMeshReadoutVector s hL (neumann_far_boundary_gt L n)
          (neumannDiagonalMesh s hL n) -
        maxwellContinuumReadoutVector s (neumannFarBoundary L n) L‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      neumann_mesh_tolerance_tendsto (fun _ => norm_nonneg _)
      (fun n => (neumann_diagonal_mesh_spec s hL n).1)
  have hc := (maxwell_continuum_vector_tendsto s L).comp
    (neumann_far_boundary_tendsto L)
  exact (tendsto_iff_of_dist (by simpa only [dist_eq_norm] using he)).mpr hc

abbrev NeumannDiagonalIndex (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) := MaxwellNormalMeshIndex s (neumannDiagonalMesh s hL n)

def neumannDiagonalH (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) : Matrix (NeumannDiagonalIndex s hL n)
      (NeumannDiagonalIndex s hL n) ℂ :=
  maxwellNormalMeshOperator s (neumannDiagonalMesh s hL n) (neumannDiagonalSpacing s hL n)

def neumannDiagonalJ (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) : Matrix (NeumannDiagonalIndex s hL n) s ℂ :=
  maxwellNormalMeshBoundary s (neumannDiagonalMesh s hL n) (neumannDiagonalSpacing s hL n)

def neumannDiagonalC (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) : Matrix s (NeumannDiagonalIndex s hL n) ℂ :=
  maxwellNormalMeshReadout s (neumannDiagonalMesh s hL n)
    (NeumannMesh.layer hL (neumann_far_boundary_gt L n) (neumannDiagonalMesh s hL n))

theorem neumann_diagonal_spin_determinant_isUnit (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) : IsUnit (scalarSpinMatrix (neumannDiagonalH s hL n)).det :=
  maxwell_spin_mesh_determinant_isUnit s _ (neumann_diagonal_spacing_positive s hL n)

theorem neumann_diagonal_spin_readout (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) (n : ℕ) :
    scalarSpinMatrix (neumannDiagonalC s hL n) *
        (scalarSpinMatrix (neumannDiagonalH s hL n))⁻¹ *
        scalarSpinMatrix (neumannDiagonalJ s hL n) =
      Matrix.diagonal (fun i : MaxwellParentIndex s =>
        (maxwellMeshReadoutVector s hL (neumann_far_boundary_gt L n)
          (neumannDiagonalMesh s hL n) i.2 : ℂ)) :=
  maxwell_spin_mesh_readout s _ (neumann_diagonal_spacing_positive s hL n) _

theorem neumann_diagonal_spin_readout_tendsto (s : Finset MaxwellMomentum) {L : ℝ}
    (hL : 0 < L) :
    Tendsto (fun n => scalarSpinMatrix (neumannDiagonalC s hL n) *
        (scalarSpinMatrix (neumannDiagonalH s hL n))⁻¹ *
        scalarSpinMatrix (neumannDiagonalJ s hL n)) atTop (𝓝 (maxwellParentPoisson L s)) := by
  simp only [neumann_diagonal_spin_readout, maxwellParentPoisson]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp (neumann_diagonal_vector_tendsto s hL)) i.2)
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact tendsto_const_nhds

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Neumann regulator audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_mesh_vector_tendsto,
    `UV.ExpandedFredholm.maxwell_continuum_vector_tendsto,
    `UV.ExpandedFredholm.neumann_far_boundary_gt,
    `UV.ExpandedFredholm.neumann_far_boundary_tendsto,
    `UV.ExpandedFredholm.neumann_mesh_tolerance_positive,
    `UV.ExpandedFredholm.neumann_mesh_tolerance_tendsto,
    `UV.ExpandedFredholm.neumann_diagonal_mesh_exists,
    `UV.ExpandedFredholm.neumann_diagonal_mesh_spec,
    `UV.ExpandedFredholm.neumann_diagonal_spacing_positive,
    `UV.ExpandedFredholm.neumann_diagonal_spacing_tendsto,
    `UV.ExpandedFredholm.neumann_diagonal_vector_tendsto,
    `UV.ExpandedFredholm.neumann_diagonal_spin_determinant_isUnit,
    `UV.ExpandedFredholm.neumann_diagonal_spin_readout,
    `UV.ExpandedFredholm.neumann_diagonal_spin_readout_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing Neumann regulator root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Neumann regulator axiom {dependency}"
  Lean.logInfo m!"Neumann regulator roots passed: {roots.size}"
  Lean.logInfo m!"Neumann regulator namespace audit passed: {names.length}"
  Lean.logInfo m!"Neumann regulator transitive axioms: {state.axioms.toList}"
