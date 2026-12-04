import UV.CompletionDiracMaxwellParent
import UV.CompletionDiracArrowChirality

/-! Gamma5 identities for the literal finite Maxwell parent blocks.

The photon identities are computed from the unsmoothed transverse Fourier
coefficients, with their actual opposite-momentum reality law. Neither
finite photon Hermiticity nor its gamma5 oddness is an assumed hypothesis.
-/

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate

namespace UV.ExpandedFredholm

def maxwellParentGamma5 (s : Finset MaxwellMomentum) :
    Matrix (MaxwellParentIndex s) (MaxwellParentIndex s) ℂ :=
  Matrix.blockDiagonal (fun _ : s => diracGamma5)

theorem maxwell_parent_gamma5_diagonal (s : Finset MaxwellMomentum) :
    maxwellParentGamma5 s =
      Matrix.diagonal (fun i : MaxwellParentIndex s => DiracArrow.chiralitySign i.1) := by
  simp only [maxwellParentGamma5, dirac_gamma5_diagonal, Matrix.blockDiagonal_diagonal,
    DiracArrow.chiralitySign, Matrix.diagonal_apply_eq]

theorem maxwell_parent_gamma5_isHermitian (s : Finset MaxwellMomentum) :
    (maxwellParentGamma5 s).IsHermitian := by
  change (maxwellParentGamma5 s)ᴴ = maxwellParentGamma5 s
  rw [maxwellParentGamma5, Matrix.blockDiagonal_conjTranspose]
  simp only [dirac_gamma5_isHermitian.eq]

theorem maxwell_parent_gamma5_square (s : Finset MaxwellMomentum) :
    maxwellParentGamma5 s * maxwellParentGamma5 s = 1 := by
  rw [maxwellParentGamma5, ← Matrix.blockDiagonal_mul]
  simp only [dirac_gamma5_square]
  exact Matrix.blockDiagonal_one

theorem free_symbol_gamma5_hermitian (m : ℝ) (k : DiracMomentum) :
    (diracGamma5 * freeDiracSymbol m k).IsHermitian := by
  change (diracGamma5 * freeDiracSymbol m k)ᴴ = diracGamma5 * freeDiracSymbol m k
  calc
    _ = freeDiracNumerator m k * diracGamma5 := by
      rw [Matrix.conjTranspose_mul, dirac_gamma5_isHermitian.eq,
        ← free_dirac_numerator_adjoint m k, Matrix.conjTranspose_conjTranspose]
    _ = diracGamma5 * freeDiracSymbol m k := by
      rw [← dirac_gamma5_numerator_conjugacy m k]
      simp only [← mul_assoc, dirac_gamma5_square, Matrix.one_mul]

theorem maxwell_parent_free_gamma5_hermitian (m : ℝ) (s : Finset MaxwellMomentum) :
    (maxwellParentGamma5 s * maxwellParentFree m s).IsHermitian := by
  rw [maxwellParentGamma5, maxwellParentFree, ← Matrix.blockDiagonal_mul]
  change (Matrix.blockDiagonal fun k : s =>
      diracGamma5 * freeDiracSymbol m (maxwellMomentum k.val))ᴴ = _
  rw [Matrix.blockDiagonal_conjTranspose]
  congr 1
  funext k
  exact (free_symbol_gamma5_hermitian m (maxwellMomentum k.val)).eq

theorem maxwell_parent_photon_isHermitian (L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) : (maxwellParentPhoton L x s).IsHermitian := by
  classical
  change (maxwellParentPhoton L x s)ᴴ = maxwellParentPhoton L x s
  ext i j
  simp only [Matrix.conjTranspose_apply, maxwellParentPhoton, Complex.star_def,
    map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro μ _
  have hc : conj (maxwellTransverseCoefficientMap L (j.2.val - i.2.val) μ x) =
      maxwellTransverseCoefficientMap L (i.2.val - j.2.val) μ x := by
    rw [← maxwell_transverse_coefficient_neg, neg_sub]
  have hg : conj (euclideanGamma μ j.1 i.1) = euclideanGamma μ i.1 j.1 := by
    have h := congrArg (fun M : DiracMatrix => M i.1 j.1)
      (euclideanGamma_isHermitian μ).eq
    exact h
  rw [hc, hg]

private theorem gamma_entry_anticommutes (μ a b : Fin 4) :
    DiracArrow.chiralitySign a * euclideanGamma μ a b =
      -(euclideanGamma μ a b * DiracArrow.chiralitySign b) := by
  have h := congrArg (fun M : DiracMatrix => M a b) (dirac_gamma5_anticommutes μ)
  simpa only [DiracArrow.chiralitySign, dirac_gamma5_diagonal,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.neg_apply] using h

theorem maxwell_parent_photon_gamma5_anticommutes (L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) :
    maxwellParentGamma5 s * maxwellParentPhoton L x s =
      -(maxwellParentPhoton L x s * maxwellParentGamma5 s) := by
  classical
  rw [maxwell_parent_gamma5_diagonal]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    maxwellParentPhoton, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  calc
    _ = maxwellTransverseCoefficientMap L (i.2.val - j.2.val) μ x *
        (DiracArrow.chiralitySign i.1 * euclideanGamma μ i.1 j.1) := by ring
    _ = _ := by rw [gamma_entry_anticommutes]; ring

theorem maxwell_parent_photon_gamma5_conjugacy (L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) :
    maxwellParentGamma5 s * maxwellParentPhoton L x s * maxwellParentGamma5 s =
      -maxwellParentPhoton L x s := by
  rw [maxwell_parent_photon_gamma5_anticommutes, neg_mul, mul_assoc,
    maxwell_parent_gamma5_square, Matrix.mul_one]

/-- Real charge times the skew vector interaction gives the Hermitian
gamma5-weighted visited block used by the curvature chart. -/
theorem maxwell_parent_vector_gamma5_hermitian (L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ) :
    (maxwellParentGamma5 s * ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s)).IsHermitian := by
  change (maxwellParentGamma5 s *
      ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s))ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    (maxwell_parent_photon_isHermitian L x s).eq,
    (maxwell_parent_gamma5_isHermitian s).eq,
    Matrix.smul_mul, Matrix.mul_smul, maxwell_parent_photon_gamma5_anticommutes]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, neg_smul, smul_neg]

section ScalarNormalBlocks

variable {b n l : Type*} [Fintype b] [Fintype n] [Fintype l]
    [DecidableEq b] [DecidableEq n] [DecidableEq l]

/-- A normal-regulator matrix acts identically on all four spin
components; its entries may still be complex. -/
def scalarSpinMatrix (A : Matrix b n ℂ) : Matrix (Fin 4 × b) (Fin 4 × n) ℂ :=
  fun i j => if i.1 = j.1 then A i.2 j.2 else 0

def scalarSpinGamma (n : Type*) [DecidableEq n] :
    Matrix (Fin 4 × n) (Fin 4 × n) ℂ :=
  Matrix.diagonal (fun i => DiracArrow.chiralitySign i.1)

omit [Fintype n] in
theorem scalar_spin_gamma_isHermitian : (scalarSpinGamma n).IsHermitian := by
  change (scalarSpinGamma n)ᴴ = scalarSpinGamma n
  rw [scalarSpinGamma, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  exact congrArg (fun M : DiracMatrix => M i.1 i.1) dirac_gamma5_isHermitian.eq

theorem scalar_spin_gamma_square : scalarSpinGamma n * scalarSpinGamma n = 1 := by
  rw [scalarSpinGamma, Matrix.diagonal_mul_diagonal]
  simp only [DiracArrow.chirality_sign_square, Matrix.diagonal_one]

omit [Fintype b] [Fintype n] [DecidableEq b] [DecidableEq n] in
theorem scalar_spin_matrix_adjoint (A : Matrix b n ℂ) :
    (scalarSpinMatrix A)ᴴ = scalarSpinMatrix Aᴴ := by
  ext i j
  by_cases he : i.1 = j.1 <;> simp [scalarSpinMatrix, Matrix.conjTranspose_apply, eq_comm, he]

theorem scalar_spin_matrix_intertwines (A : Matrix b n ℂ) :
    scalarSpinGamma b * scalarSpinMatrix A = scalarSpinMatrix A * scalarSpinGamma n := by
  ext i j
  simp only [scalarSpinGamma, Matrix.diagonal_mul, Matrix.mul_diagonal, scalarSpinMatrix]
  by_cases h : i.1 = j.1
  · simp only [h, mul_comm]
  · simp only [if_neg h, mul_zero, zero_mul]

/-- The three owners use their own copies of the same spin involution.
No curvature-copy or jet label is added to the integration index. -/
def normalOwnerGamma (Gb : Matrix b b ℂ) (Gn : Matrix n n ℂ) :
    Matrix (b ⊕ (n ⊕ n)) (b ⊕ (n ⊕ n)) ℂ :=
  Matrix.fromBlocks Gb 0 0 (Matrix.fromBlocks Gn 0 0 Gn)

omit [DecidableEq b] [DecidableEq n] [DecidableEq l] in
/-- Algebraic three-owner identity, with the individual commutation
relations exposed for the actual spin-scalar specialization below. -/
theorem normal_owner_gamma_hermitian
    (Gb : Matrix b b ℂ) (Gn : Matrix n n ℂ) (Gl : Matrix l l ℂ)
    (H : Matrix n n ℂ) (J : Matrix n b ℂ) (C : Matrix l n ℂ)
    (V : Matrix l l ℂ) (D : Matrix b b ℂ)
    (hGb : Gb.IsHermitian) (hGn : Gn.IsHermitian) (hGl : Gl.IsHermitian)
    (hD : (Gb * D).IsHermitian) (hV : (Gl * V).IsHermitian)
    (hH : Gn * H = H * Gn) (hJ : Gn * J = J * Gb) (hC : Gl * C = C * Gn) :
    (normalOwnerGamma Gb Gn * ChargedDirichlet.normalParentMatrix H J C V D).IsHermitian := by
  have hCH : Gn * Cᴴ = Cᴴ * Gl := by
    have h := congrArg Matrix.conjTranspose hC
    simpa only [Matrix.conjTranspose_mul, hGn.eq, hGl.eq] using h.symm
  have hB : (Gn * (Cᴴ * V * C)).IsHermitian := by
    have he : Gn * (Cᴴ * V * C) = Cᴴ * (Gl * V) * C := by
      calc
        _ = (Gn * Cᴴ) * V * C := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hCH]; simp only [Matrix.mul_assoc]
    rw [he]
    exact Matrix.isHermitian_conjTranspose_mul_mul C hV
  have hHad : (Gn * Hᴴ)ᴴ = Gn * H := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGn.eq]
    exact hH.symm
  have hJad : (Matrix.fromCols (0 : Matrix b n ℂ) (-(Gb * Jᴴ)))ᴴ =
      Matrix.fromRows 0 (-(Gn * J)) := by
    simp only [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hGb.eq, ← hJ]
  have hhidden : (Matrix.fromBlocks (Gn * (Cᴴ * V * C)) (Gn * Hᴴ)
      (Gn * H) (0 : Matrix n n ℂ)).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hB hHad Matrix.isHermitian_zero
  have he : normalOwnerGamma Gb Gn * ChargedDirichlet.normalParentMatrix H J C V D =
      Matrix.fromBlocks (Gb * D) (Matrix.fromCols 0 (-(Gb * Jᴴ)))
        (Matrix.fromRows 0 (-(Gn * J)))
        (Matrix.fromBlocks (Gn * (Cᴴ * V * C)) (Gn * Hᴴ) (Gn * H) 0) := by
    simp only [normalOwnerGamma, ChargedDirichlet.normalParentMatrix,
      ChargedDirichlet.hidden, Matrix.fromBlocks_multiply, Matrix.mul_fromCols,
      Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_neg, neg_zero, add_zero, zero_add]
  rw [he]
  exact Matrix.IsHermitian.fromBlocks hD hJad hhidden

end ScalarNormalBlocks

/-- The literal finite Maxwell parent with spin-scalar normal geometry,
retained as one independent triple of owners `(ψ, χ, λ)`. -/
def maxwellSpinScalarParent {n : Type*} [Fintype n] [DecidableEq n]
    (m L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :=
  ChargedDirichlet.normalParentMatrix (scalarSpinMatrix H) (scalarSpinMatrix J)
    (scalarSpinMatrix C) ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s)
    (maxwellParentFree m s)

theorem maxwell_spin_scalar_parent_gamma_hermitian {n : Type*}
    [Fintype n] [DecidableEq n]
    (m L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    (normalOwnerGamma (maxwellParentGamma5 s) (scalarSpinGamma n) *
      maxwellSpinScalarParent m L x s e H J C).IsHermitian := by
  have hs : maxwellParentGamma5 s = scalarSpinGamma s :=
    maxwell_parent_gamma5_diagonal s
  exact normal_owner_gamma_hermitian (maxwellParentGamma5 s) (scalarSpinGamma n)
    (maxwellParentGamma5 s) (scalarSpinMatrix H) (scalarSpinMatrix J) (scalarSpinMatrix C)
    ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s) (maxwellParentFree m s)
    (maxwell_parent_gamma5_isHermitian s) scalar_spin_gamma_isHermitian
    (maxwell_parent_gamma5_isHermitian s) (maxwell_parent_free_gamma5_hermitian m s)
    (maxwell_parent_vector_gamma5_hermitian L x s e) (scalar_spin_matrix_intertwines H)
    (by rw [hs]; exact scalar_spin_matrix_intertwines J)
    (by rw [hs]; exact scalar_spin_matrix_intertwines C)

section PhysicalCurvature

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev MaxwellArrowCarrier (s : Finset MaxwellMomentum) (n : Type*) := s ⊕ (n ⊕ n)

/-- This is only a reordering of the three physical owners and their
four spin components. It creates no new independent generators. -/
def maxwellArrowOwnerEquiv (s : Finset MaxwellMomentum) (n : Type*) :
    (MaxwellArrowCarrier s n × Fin 4) ≃
      (MaxwellParentIndex s ⊕ ((Fin 4 × n) ⊕ (Fin 4 × n))) where
  toFun i := match i.1 with
    | Sum.inl k => Sum.inl (i.2, k)
    | Sum.inr (Sum.inl k) => Sum.inr (Sum.inl (i.2, k))
    | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr (i.2, k))
  invFun i := match i with
    | Sum.inl (a, k) => (Sum.inl k, a)
    | Sum.inr (Sum.inl (a, k)) => (Sum.inr (Sum.inl k), a)
    | Sum.inr (Sum.inr (a, k)) => (Sum.inr (Sum.inr k), a)
  left_inv i := by rcases i with ⟨k, a⟩; rcases k with k | k | k <;> rfl
  right_inv i := by rcases i with ⟨a, k⟩ | ⟨a, k⟩ | ⟨a, k⟩ <;> rfl

private def normalOwnerSpin (s : Finset MaxwellMomentum) (n : Type*) :
    MaxwellParentIndex s ⊕ ((Fin 4 × n) ⊕ (Fin 4 × n)) → Fin 4 :=
  Sum.elim Prod.fst (Sum.elim Prod.fst Prod.fst)

omit [Fintype n] in
theorem maxwell_normal_owner_gamma_diagonal (s : Finset MaxwellMomentum) :
    normalOwnerGamma (maxwellParentGamma5 s) (scalarSpinGamma n) =
      Matrix.diagonal (fun i => DiracArrow.chiralitySign (normalOwnerSpin s n i)) := by
  rw [maxwell_parent_gamma5_diagonal]
  ext i j
  rcases i with ⟨a, k⟩ | ⟨a, k⟩ | ⟨a, k⟩ <;>
    rcases j with ⟨b, l⟩ | ⟨b, l⟩ | ⟨b, l⟩
  all_goals simp [normalOwnerGamma, scalarSpinGamma, normalOwnerSpin, Matrix.diagonal_apply]

theorem maxwell_normal_owner_gamma_reindex (s : Finset MaxwellMomentum) :
    (normalOwnerGamma (maxwellParentGamma5 s) (scalarSpinGamma n)).submatrix
      (maxwellArrowOwnerEquiv s n) (maxwellArrowOwnerEquiv s n) =
      DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) := by
  rw [maxwell_normal_owner_gamma_diagonal, Matrix.submatrix_diagonal_equiv]
  unfold DiracArrow.ownerGamma5
  congr 1
  funext i
  rcases i with ⟨k, a⟩
  rcases k with k | k | k <;> rfl

def maxwellArrowParentMatrix (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :=
  (maxwellSpinScalarParent m L x s e H J C).submatrix
    (maxwellArrowOwnerEquiv s n) (maxwellArrowOwnerEquiv s n)

theorem maxwell_arrow_weighted_parent_isHermitian (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
      maxwellArrowParentMatrix m L x s e H J C).IsHermitian := by
  have h := (maxwell_spin_scalar_parent_gamma_hermitian m L x s e H J C).submatrix
    (maxwellArrowOwnerEquiv s n)
  rw [← Matrix.submatrix_mul_equiv _ _ (maxwellArrowOwnerEquiv s n)
    (maxwellArrowOwnerEquiv s n) (maxwellArrowOwnerEquiv s n),
    maxwell_normal_owner_gamma_reindex] at h
  exact h

/-- Literal selected `1/2 ReStr` pairings of four-spin arrow copies.
All copies live in the common algebra of `(ψ, χ, λ)` and their duals. -/
def maxwellArrowCurvature (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    DiracArrow.OwnerAlgebra (MaxwellArrowCarrier s n × Fin 4) :=
  ∑ k, ∑ l, DiracArrow.ownerRealPart (MaxwellArrowCarrier s n × Fin 4)
    (DiracArrow.spinCopyDensity
      (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
        maxwellArrowParentMatrix m L x s e H J C) k l)

theorem maxwell_arrow_curvature_eq_weighted_parent (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    maxwellArrowCurvature m L x s e H J C =
      DiracArrow.quadraticAction (MaxwellArrowCarrier s n × Fin 4)
        (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
          maxwellArrowParentMatrix m L x s e H J C) :=
  DiracArrow.real_spin_copy_sum _ (maxwell_arrow_weighted_parent_isHermitian m L x s e H J C)

/-- The constant dual-spinor row change recovers the actual full
independent Euclidean parent action, with every owner retained. -/
theorem maxwell_arrow_curvature_row_change (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    DiracArrow.gamma5RowSubstitution (maxwellArrowCurvature m L x s e H J C) =
      DiracArrow.quadraticAction (MaxwellArrowCarrier s n × Fin 4)
        (maxwellArrowParentMatrix m L x s e H J C) := by
  rw [maxwell_arrow_curvature_eq_weighted_parent, DiracArrow.gamma5_row_action]

/-- The row change has unit determinant on every full spin owner.
The finite Berezin value is exactly that of the same physical parent. -/
theorem maxwell_arrow_weighted_berezin_eq_parent (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    ChargedDirichlet.finiteBerezin
        (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
          maxwellArrowParentMatrix m L x s e H J C) =
      ChargedDirichlet.finiteBerezin (maxwellSpinScalarParent m L x s e H J C) := by
  simp only [ChargedDirichlet.finite_berezin_eq_det, Matrix.det_mul,
    DiracArrow.owner_gamma5_det, one_mul, maxwellArrowParentMatrix,
    Matrix.det_submatrix_equiv_self]

end PhysicalCurvature

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Physical parent symmetry audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_parent_free_gamma5_hermitian,
    `UV.ExpandedFredholm.maxwell_parent_photon_isHermitian,
    `UV.ExpandedFredholm.maxwell_parent_photon_gamma5_anticommutes,
    `UV.ExpandedFredholm.maxwell_parent_photon_gamma5_conjugacy,
    `UV.ExpandedFredholm.maxwell_parent_vector_gamma5_hermitian,
    `UV.ExpandedFredholm.scalar_spin_matrix_intertwines,
    `UV.ExpandedFredholm.maxwell_spin_scalar_parent_gamma_hermitian,
    `UV.ExpandedFredholm.maxwell_arrow_weighted_parent_isHermitian,
    `UV.ExpandedFredholm.maxwell_arrow_curvature_eq_weighted_parent,
    `UV.ExpandedFredholm.maxwell_arrow_curvature_row_change,
    `UV.ExpandedFredholm.maxwell_arrow_weighted_berezin_eq_parent]
  for name in roots do
    unless env.contains name do throwError "Missing physical parent symmetry root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ExpandedFredholm).isPrefixOf name || (`UV.DiracArrow).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionDirac" ||
        name.toString.startsWith "_private.UV.ExpandedFredholm" then
      some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved physical parent symmetry axiom {dependency}"
  Lean.logInfo m!"Physical parent symmetry roots passed: {roots.size}"
  Lean.logInfo m!"Physical parent symmetry namespace audit passed: {names.length}"
  Lean.logInfo m!"Physical parent symmetry transitive axioms: {state.axioms.toList}"
