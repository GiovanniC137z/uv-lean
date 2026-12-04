import UV.CompletionRootMagneticTraceFromRows
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual finite-component operators over a Hilbert space, with a
constructed complete product Hilbert basis. The trace calculation is
proved for the actual block operator; it is not a stipulated transfer
from a formal finite-dimensional trace.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate

namespace UV.RootMagneticFiniteBlocks

abbrev FiniteCarrier (K H : Type*) := PiLp 2 (fun _ : K => H)

variable {K H ι : Type*} [Fintype K] [DecidableEq K]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def blockOperator (M : Matrix K K ℂ) (T : H →L[ℂ] H) :
    FiniteCarrier K H →L[ℂ] FiniteCarrier K H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : K => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      ∑ j, M i j • (T.comp (PiLp.proj 2 (fun _ : K => H) j))))

omit [DecidableEq K] [CompleteSpace H] in
theorem blockOperator_apply (M : Matrix K K ℂ) (T : H →L[ℂ] H)
    (f : FiniteCarrier K H) (i : K) :
    blockOperator M T f i = ∑ j, M i j • T (f j) := by
  simp [blockOperator, ContinuousLinearMap.sum_apply]

omit [DecidableEq K] [CompleteSpace H] in
theorem blockOperator_comp (M N : Matrix K K ℂ) (S T : H →L[ℂ] H) :
    (blockOperator M S).comp (blockOperator N T) =
      blockOperator (M * N) (S.comp T) := by
  ext f i
  simp only [ContinuousLinearMap.comp_apply, blockOperator_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

omit [CompleteSpace H] in
theorem blockOperator_one_id :
    blockOperator (1 : Matrix K K ℂ) (ContinuousLinearMap.id ℂ H) =
      ContinuousLinearMap.id ℂ (FiniteCarrier K H) := by
  classical
  ext f i
  simp [blockOperator_apply, Matrix.one_apply]

omit [DecidableEq K] in
theorem blockOperator_adjoint (M : Matrix K K ℂ) (T : H →L[ℂ] H) :
    (blockOperator M T).adjoint = blockOperator M.conjTranspose T.adjoint := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, blockOperator_apply, inner_sum, sum_inner,
    inner_smul_left, inner_smul_right, Matrix.conjTranspose_apply,
    starRingEnd_apply, star_star, ContinuousLinearMap.adjoint_inner_left]
  rw [Finset.sum_comm]

def blockVector (B : HilbertBasis ι ℂ H) (p : K × ι) : FiniteCarrier K H := by
  classical
  exact WithLp.toLp 2 (Pi.single p.1 (B p.2))

omit [CompleteSpace H] in
theorem blockVector_inner_left (B : HilbertBasis ι ℂ H) (p : K × ι)
    (f : FiniteCarrier K H) :
    ⟪blockVector B p, f⟫_ℂ = ⟪B p.2, f p.1⟫_ℂ := by
  classical
  simp only [blockVector, PiLp.inner_apply, PiLp.toLp_apply]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [CompleteSpace H] in
theorem blockVector_inner_right (B : HilbertBasis ι ℂ H) (p : K × ι)
    (f : FiniteCarrier K H) :
    ⟪f, blockVector B p⟫_ℂ = ⟪f p.1, B p.2⟫_ℂ := by
  classical
  simp only [blockVector, PiLp.inner_apply, PiLp.toLp_apply]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [CompleteSpace H] in
theorem blockVector_orthonormal (B : HilbertBasis ι ℂ H) :
    Orthonormal ℂ (blockVector (K := K) B) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, j⟩ ⟨k, l⟩
  rw [blockVector_inner_left]
  by_cases hik : i = k
  · subst k
    simpa [blockVector] using (orthonormal_iff_ite.mp B.orthonormal j l)
  · simp [blockVector, hik]

omit [CompleteSpace H] in
theorem blockVector_total (B : HilbertBasis ι ℂ H) :
    (Submodule.span ℂ (Set.range (blockVector (K := K) B)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  change f = 0
  apply PiLp.ext
  intro i
  have hcoord : B.repr (f i) = 0 := by
    ext j
    rw [B.repr_apply_apply]
    have h := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (i, j))) hf
    simpa only [blockVector_inner_left] using h
  exact B.repr.injective (by simpa using hcoord)

def blockBasis (B : HilbertBasis ι ℂ H) : HilbertBasis (K × ι) ℂ (FiniteCarrier K H) :=
  HilbertBasis.mkOfOrthogonalEqBot (blockVector_orthonormal B) (blockVector_total B)

theorem blockBasis_apply (B : HilbertBasis ι ℂ H) (p : K × ι) :
    blockBasis (K := K) B p = blockVector B p := by
  simp [blockBasis]

theorem blockBasis_diagonal (B : HilbertBasis ι ℂ H) (M : Matrix K K ℂ)
    (T : H →L[ℂ] H) (p : K × ι) :
    ⟪blockOperator M T (blockBasis B p), blockBasis B p⟫_ℂ =
      conj (M p.1 p.1) * ⟪T (B p.2), B p.2⟫_ℂ := by
  classical
  rw [blockBasis_apply, blockVector_inner_right, blockOperator_apply]
  simp only [blockVector, PiLp.toLp_apply]
  rw [Finset.sum_eq_single p.1]
  · simp [inner_smul_left]
  · intro j _ hj
    simp [hj]
  · simp

/-- Exact finite-component trace assembly. Reality of the scalar
diagonal and its summability are separate hypotheses, both obtained
from the actual localized positive scalar heat operator below. -/
theorem block_trace (B : HilbertBasis ι ℂ H) (M : Matrix K K ℂ)
    (T : H →L[ℂ] H) (hreal : ∀ j, (⟪T (B j), B j⟫_ℂ).im = 0)
    (hs : Summable (fun j => (⟪T (B j), B j⟫_ℂ).re)) :
    Summable (fun p : K × ι =>
      (⟪blockOperator M T (blockBasis B p), blockBasis B p⟫_ℂ).re) ∧
      (∑' p : K × ι,
        (⟪blockOperator M T (blockBasis B p), blockBasis B p⟫_ℂ).re) =
        (Matrix.trace M).re * (∑' j, (⟪T (B j), B j⟫_ℂ).re) := by
  have hdiag (p : K × ι) :
      (⟪blockOperator M T (blockBasis B p), blockBasis B p⟫_ℂ).re =
        (M p.1 p.1).re * (⟪T (B p.2), B p.2⟫_ℂ).re := by
    rw [blockBasis_diagonal, Complex.mul_re, Complex.conj_re, hreal]
    simp
  have hf : Summable (fun i : K => ‖(M i i).re‖) := (hasSum_fintype _).summable
  have hg : Summable (fun j => ‖(⟪T (B j), B j⟫_ℂ).re‖) := hs.norm
  constructor
  · simpa only [hdiag] using summable_mul_of_summable_norm hf hg
  · simp_rw [hdiag]
    rw [← tsum_mul_tsum_of_summable_norm hf hg]
    congr 1
    simp only [tsum_fintype, Matrix.trace, Complex.re_sum, Matrix.diag_apply]

theorem factor_diagonal_real (A : H →L[ℂ] H) (f : H) :
    (⟪(A.comp A.adjoint) f, f⟫_ℂ).im = 0 := by
  have h : ⟪(A.comp A.adjoint) f, f⟫_ℂ =
      ⟪A.adjoint f, A.adjoint f⟫_ℂ := by
    simpa only [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply] using
      ContinuousLinearMap.adjoint_inner_left A.adjoint f (A.adjoint f)
  rw [h]
  exact inner_self_im (𝕜 := ℂ) (A.adjoint f)

theorem factor_diagonal_value (A : H →L[ℂ] H) (f : H) :
    (⟪(A.comp A.adjoint) f, f⟫_ℂ).re = ‖A.adjoint f‖ ^ 2 := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left A.adjoint f).symm

/-- A finite positive trace calculated in one complete basis is the
same trace in every Hilbert basis. The comparison uses Parseval for the
actual half-factor, not a declared basis-independence convention. -/
theorem factor_trace_all_bases {κ : Type*} (A : H →L[ℂ] H)
    (B : HilbertBasis ι ℂ H) (C : HilbertBasis κ ℂ H)
    (hs : Summable (fun i => (⟪(A.comp A.adjoint) (B i), B i⟫_ℂ).re)) :
    Summable (fun j => (⟪(A.comp A.adjoint) (C j), C j⟫_ℂ).re) ∧
      (∑' j, (⟪(A.comp A.adjoint) (C j), C j⟫_ℂ).re) =
        ∑' i, (⟪(A.comp A.adjoint) (B i), B i⟫_ℂ).re := by
  have hAdj : Summable (fun i => ‖A.adjoint (B i)‖ ^ 2) := by
    simpa only [factor_diagonal_value] using hs
  have hA : Summable (fun i => ‖A (B i)‖ ^ 2) := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      (UV.ExpandedHilbertSchmidt.adjoint_columns_bound B B A.adjoint hAdj).1
  constructor
  · simpa only [factor_diagonal_value] using
      (UV.ExpandedHilbertSchmidt.adjoint_columns_bound B C A hA).1
  · simp_rw [factor_diagonal_value]
    exact (UV.ExpandedHilbertSchmidt.adjoint_columns_eq B C A hA).trans
      (UV.ExpandedHilbertSchmidt.adjoint_columns_eq B B A hA).symm

end UV.RootMagneticFiniteBlocks

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the finite Hilbert block audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticFiniteBlocks.blockOperator_apply,
    `UV.RootMagneticFiniteBlocks.blockOperator_comp,
    `UV.RootMagneticFiniteBlocks.blockOperator_one_id,
    `UV.RootMagneticFiniteBlocks.blockOperator_adjoint,
    `UV.RootMagneticFiniteBlocks.blockVector_inner_left,
    `UV.RootMagneticFiniteBlocks.blockVector_inner_right,
    `UV.RootMagneticFiniteBlocks.blockVector_orthonormal,
    `UV.RootMagneticFiniteBlocks.blockVector_total,
    `UV.RootMagneticFiniteBlocks.blockBasis_apply,
    `UV.RootMagneticFiniteBlocks.blockBasis_diagonal,
    `UV.RootMagneticFiniteBlocks.block_trace,
    `UV.RootMagneticFiniteBlocks.factor_diagonal_real,
    `UV.RootMagneticFiniteBlocks.factor_diagonal_value,
    `UV.RootMagneticFiniteBlocks.factor_trace_all_bases
  ]
  for name in roots do
    unless env.contains name do throwError "Missing finite Hilbert block theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticFiniteBlocks).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticFiniteBlocks"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved finite Hilbert block axiom {name}"
  Lean.logInfo m!"Finite Hilbert block public roots: {roots.size}"
  Lean.logInfo m!"Finite Hilbert block compiled declarations: {names.length}"
  Lean.logInfo m!"Finite Hilbert block transitive axioms: {state.axioms.toList}"
