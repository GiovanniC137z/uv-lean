import UV.CompletionNeumannCurvaturePushforward
import UV.CompletionDiracArrowOpenSources
import Lean.Util.CollectAxioms

/-! The actual Neumann normal limit of the local curvature with literal
charged endpoint insertions. The free denominator is the same unsourced
one used for the closed integral. Both geometric premises are supplied
by the constructed mesh, independently of the field and charge. -/

noncomputable section
open Matrix Filter
open scoped Topology

namespace UV.ExpandedFredholm

variable {r : Type*} [Fintype r] [DecidableEq r]

def maxwellNeumannOpenBerezin (m : ℝ) {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (n : ℕ) : ℂ :=
  maxwellLocalArrowSourceBerezin m L x s e
    (neumannDiagonalH s hL n) (neumannDiagonalJ s hL n) (neumannDiagonalC s hL n) R Q

def maxwellNeumannRelativeOpenBerezin (m : ℝ) {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (n : ℕ) : ℂ :=
  maxwellNeumannOpenBerezin m hL x s e R Q n / maxwellNeumannBerezin m hL x s 0 n

theorem maxwell_neumann_curvature_open_pushforward {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    Tendsto (maxwellNeumannRelativeOpenBerezin m hL x s e R Q) atTop
      (𝓝 (maxwellParentBorderedCutoff hm L x s (e : ℂ) R Q)) := by
  have h := maxwell_normal_bordered_parent_pushforward atTop
    (fun n => Fin 4 × NeumannDiagonalIndex s hL n) hm hL x s (e : ℂ)
    (fun n => scalarSpinMatrix (neumannDiagonalH s hL n))
    (fun n => scalarSpinMatrix (neumannDiagonalJ s hL n))
    (fun n => scalarSpinMatrix (neumannDiagonalC s hL n)) R Q
    (neumann_diagonal_spin_determinant_isUnit s hL)
    (neumann_diagonal_spin_readout_tendsto s hL)
  change Tendsto (fun n => maxwellNeumannRelativeOpenBerezin m hL x s e R Q n) atTop _
  simpa only [maxwellNeumannRelativeOpenBerezin, maxwellNeumannOpenBerezin,
    maxwellLocalArrowSourceBerezin, maxwell_local_arrow_source_gaussian,
    maxwellNeumannBerezin, maxwell_local_arrow_curvature_gaussian,
    maxwellSpinScalarParent, Complex.ofReal_zero, mul_zero, zero_smul] using h

def maxwellCurvatureNormalOpenCutoff (m : ℝ) {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) : ℂ :=
  limUnder atTop (maxwellNeumannRelativeOpenBerezin m hL x s e R Q)

theorem maxwell_curvature_normal_open_cutoff_eq {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    maxwellCurvatureNormalOpenCutoff m hL x s e R Q =
      maxwellParentBorderedCutoff hm L x s (e : ℂ) R Q :=
  (maxwell_neumann_curvature_open_pushforward hm hL x s e R Q).limUnder_eq

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Neumann open curvature pushforward audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_neumann_curvature_open_pushforward,
    `UV.ExpandedFredholm.maxwell_curvature_normal_open_cutoff_eq]
  for name in roots do
    unless env.contains name do throwError "Missing Neumann open curvature pushforward root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Neumann open curvature pushforward axiom {dependency}"
  Lean.logInfo m!"Neumann open curvature pushforward roots passed: {roots.size}"
  Lean.logInfo m!"Neumann open curvature pushforward namespace audit passed: {names.length}"
  Lean.logInfo m!"Neumann open curvature pushforward transitive axioms: {state.axioms.toList}"
