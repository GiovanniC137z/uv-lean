import UV.CompletionBorderedFormalSeries
import UV.CompletionDeterminantOrderings
import UV.ExpandedFredholmAnalyticFoundations
import Mathlib.Algebra.Polynomial.Roots
import Lean.Util.CollectAxioms

/-! Ordered closed words inside the literal bordered source coefficient.

These are pointwise complex matrix identities. The closed determinant
coefficient is replaced by unrestricted ordered carrier words with its
proved factorial. It is multiplied by the entire open-chain expression
before any Gaussian expectation. This preserves the contractions between
different closed and open components.
-/

noncomputable section
open Matrix Finset

namespace UV.FormalBordered

variable {n e : Type*} [Fintype n] [DecidableEq n]

/-- Polynomial identity for the actual affine determinant. Evaluation at
every complex coupling is obtained from the existing principal-minor
identity, so the coefficient formula is independent of a formal inverse. -/
theorem affine_polynomial_principal_minors (A : Matrix n n ℂ) :
    (affinePolynomial A).det =
      ∑ t : Finset n, Polynomial.monomial t.card
        (Matrix.det (fun i j : t => A i j)) := by
  classical
  apply Polynomial.funext
  intro z
  have he : ((affinePolynomial A).det).eval z = (1 + z • A).det := by
    change (Polynomial.evalRingHom z) ((affinePolynomial A).det) = _
    rw [RingHom.map_det, affine_polynomial_eval]
  rw [he, SectorPlane.schur_det_principal_minors]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro t _
  change Matrix.det (z • (fun i j : t => A i j) : Matrix t t ℂ) = _
  rw [Matrix.det_smul, Fintype.card_coe]
  ring

theorem affine_polynomial_coefficient_principal (A : Matrix n n ℂ) (k : ℕ) :
    ((affinePolynomial A).det).coeff k =
      ∑ t : Finset n, if t.card = k then Matrix.det (fun i j : t => A i j) else 0 := by
  rw [affine_polynomial_principal_minors]
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]

/-- Repeated charged labels are included in the ordered sum. Their
vanishing and the exact factorial are consequences of alternation. -/
theorem affine_polynomial_coefficient_ordered (A : Matrix n n ℂ) (k : ℕ) :
    ((affinePolynomial A).det).coeff k =
      (k.factorial : ℂ)⁻¹ * ∑ q : Fin k → n,
        Matrix.det (fun i j : Fin k => A (q i) (q j)) := by
  rw [affine_polynomial_coefficient_principal]
  exact UV.DeterminantOrderings.principal_minor_sum_eq_ordered_tuples A k

theorem affine_series_coefficient_ordered (A : Matrix n n ℂ) (k : ℕ) :
    PowerSeries.coeff k (affinePencil A).det =
      (k.factorial : ℂ)⁻¹ * ∑ q : Fin k → n,
        Matrix.det (fun i j : Fin k => A (q i) (q j)) := by
  have he : (((affinePolynomial A).det : Polynomial ℂ) : PowerSeries ℂ) =
      (affinePencil A).det := by
    change Polynomial.coeToPowerSeries.ringHom ((affinePolynomial A).det) = _
    rw [RingHom.map_det, affine_polynomial_series]
  rw [← he]
  simpa only [Polynomial.coeff_coe] using affine_polynomial_coefficient_ordered A k

variable [Fintype e] [DecidableEq e]

/-- Every literal bordered coefficient contains the full ordered closed
factor and every permutation and length allocation of the open paths.
This identity is taken before averaging the common field. -/
theorem bordered_polynomial_ordered_coefficient (A : Matrix n n ℂ)
    (readout : Matrix e n ℂ) (endpoint : Matrix n e ℂ) (k : ℕ) :
    ((borderedPolynomial A readout endpoint).det).coeff k =
      ∑ p ∈ Finset.antidiagonal k,
        ((p.1.factorial : ℂ)⁻¹ * ∑ q : Fin p.1 → n,
          Matrix.det (fun i j : Fin p.1 => A (q i) (q j))) *
          (∑ σ : Equiv.Perm e, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset e) p.2,
              ∏ i : e, (readout * (-A) ^ (lengths i) * endpoint) (σ i) i) := by
  rw [bordered_polynomial_coefficient]
  apply Finset.sum_congr rfl
  intro p _
  rw [affine_series_coefficient_ordered]

/-- The closed determinant in the preceding identity has its actual
permutation sign and every ordered interaction entry. Multiplication
still precedes the common photon expectation. -/
theorem bordered_polynomial_closed_permutation_coefficient (A : Matrix n n ℂ)
    (readout : Matrix e n ℂ) (endpoint : Matrix n e ℂ) (k : ℕ) :
    ((borderedPolynomial A readout endpoint).det).coeff k =
      ∑ p ∈ Finset.antidiagonal k,
        ((p.1.factorial : ℂ)⁻¹ * ∑ q : Fin p.1 → n,
          ∑ τ : Equiv.Perm (Fin p.1), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin p.1, A (q (τ i)) (q i)) *
          (∑ σ : Equiv.Perm e, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset e) p.2,
              ∏ i : e, (readout * (-A) ^ (lengths i) * endpoint) (σ i) i) := by
  rw [bordered_polynomial_ordered_coefficient]
  simp only [Matrix.det_apply']

end UV.FormalBordered

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Bordered ordered coefficient audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.FormalBordered.affine_polynomial_principal_minors,
    `UV.FormalBordered.affine_polynomial_coefficient_principal,
    `UV.FormalBordered.affine_polynomial_coefficient_ordered,
    `UV.FormalBordered.affine_series_coefficient_ordered,
    `UV.FormalBordered.bordered_polynomial_ordered_coefficient,
    `UV.FormalBordered.bordered_polynomial_closed_permutation_coefficient]
  for name in roots do
    unless env.contains name do throwError "Missing bordered ordered coefficient root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved bordered ordered coefficient axiom {dependency}"
  Lean.logInfo m!"Bordered ordered coefficient roots passed: {roots.size}"
  Lean.logInfo m!"Bordered ordered coefficient namespace audit passed: {names.length}"
  Lean.logInfo m!"Bordered ordered coefficient transitive axioms: {state.axioms.toList}"
