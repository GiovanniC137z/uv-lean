import UV.CompletionDiracMaxwellParent
import UV.CompletionDiracMaxwellFiniteGraphs
import UV.CompletionDiracMaxwellGraphBounds
import UV.CompletionBorderedFormalSeries
import Lean.Util.CollectAxioms

/-! The actual finite bordered Maxwell source and its full Wick expansion.

The interaction is inserted only in the charged block. The source
blocks remain `S * Q` and `-R`, with the same ordinary free propagator
as in the once-normalized parent. The exact expectation is expressed
by the generic affine determinant expansion, so it remains valid at
zeros of the interacting determinant.

The zero-charge endpoint identifies the complete free open-path
contribution. A formal-series identity also retains mixed zero-length
and active open chains in the coefficients of this same source
polynomial. Fixed Fourier-spin readout matrices are provided explicitly.
Transport of the matrix powers and closed factors to one positional
Wick list and the physical graph incidence remains separate work.
-/

noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate

namespace UV.ExpandedFredholm

variable {r : Type*} [Fintype r] [DecidableEq r]

def maxwellParentOpenBase (m : ℝ) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    Matrix (MaxwellParentIndex s ⊕ r) (MaxwellParentIndex s ⊕ r) ℂ :=
  Matrix.fromBlocks 1 (maxwellParentFreeInverse m s * Q) (-R) 0

def maxwellParentOpenTransfer (s : Finset MaxwellMomentum) :
    (MaxwellParentIndex s ⊕ r) → (MaxwellParentIndex s ⊕ r) → MaxwellMomentum
  | .inl i, .inl j => i.2.val - j.2.val
  | _, _ => 0

def maxwellParentOpenCoefficient (m L : ℝ) (s : Finset MaxwellMomentum) (z : ℂ) :
    (MaxwellParentIndex s ⊕ r) → (MaxwellParentIndex s ⊕ r) → Fin 4 → ℂ
  | .inl i, .inl j => fun μ => (Complex.I * z) *
      maxwellDiracVertexCoefficient m L (i.2.val, i.1) (j.2.val, j.1) μ
  | _, _ => fun _ => 0

def maxwellParentOpenMatrix {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    Matrix (MaxwellParentIndex s ⊕ r) (MaxwellParentIndex s ⊕ r) ℂ :=
  Matrix.fromBlocks
    (1 + (Complex.I * z) •
      (maxwellDiracCutoffMatrix hm L x (maxwellFullSpinCutoff s)).submatrix
        (maxwellParentCutoffEquiv s) (maxwellParentCutoffEquiv s))
    (maxwellParentFreeInverse m s * Q) (-R) 0

theorem maxwell_parent_open_matrix_det {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    (maxwellParentOpenMatrix hm L x s z R Q).det =
      maxwellParentBorderedCutoff hm L x s z R Q := rfl

def maxwellParentOpenGraphSum (m L : ℝ) (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) : ℂ :=
  maxwellFiniteDetWick (maxwellParentOpenBase m s R Q)
    (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s z)

omit [Fintype r] [DecidableEq r] in
/-- The affine specialization is derived entry by entry from the
actual Maxwell seed readout. There is no random interaction in an
external source row or column. -/
theorem maxwell_parent_open_matrix_affine {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    ∀ᵐ ω ∂maxwellGaussianMeasure,
      maxwellParentOpenMatrix hm L (maxwellGaussianSeed L ω) s z R Q =
        maxwellFiniteAffineMatrix (maxwellParentOpenBase m s R Q)
          (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s z) ω := by
  filter_upwards [maxwell_gaussian_seed_transverse_coordinates hL] with ω hω
  ext i j
  rcases i with i | a <;> rcases j with j | b
  · simp only [maxwellParentOpenMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
      maxwell_dirac_cutoff_matrix_apply hm hL, maxwellParentCutoffEquiv,
      maxwellFiniteAffineMatrix, maxwellParentOpenBase, maxwellFiniteVertex,
      maxwellParentOpenTransfer, maxwellParentOpenCoefficient,
      maxwellDiracVertexCoefficient, Equiv.coe_fn_mk, hω, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro μ _
    ring
  · simp [maxwellParentOpenMatrix, maxwellFiniteAffineMatrix, maxwellParentOpenBase,
      maxwellFiniteVertex, maxwellParentOpenTransfer, maxwellParentOpenCoefficient]
  · simp [maxwellParentOpenMatrix, maxwellFiniteAffineMatrix, maxwellParentOpenBase,
      maxwellFiniteVertex, maxwellParentOpenTransfer, maxwellParentOpenCoefficient]
  · simp [maxwellParentOpenMatrix, maxwellFiniteAffineMatrix, maxwellParentOpenBase,
      maxwellFiniteVertex, maxwellParentOpenTransfer, maxwellParentOpenCoefficient]

/-- Exact finite expectation/Wick identity for the same bordered
source supplied by the normal parent pushforward. It requires no
inverse of the interacting charged block. -/
theorem maxwell_parent_open_graph_identity {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    Integrable (fun ω => maxwellParentBorderedCutoff hm L (maxwellGaussianSeed L ω)
        s z R Q) maxwellGaussianMeasure ∧
      (∫ ω, maxwellParentBorderedCutoff hm L (maxwellGaussianSeed L ω)
        s z R Q ∂maxwellGaussianMeasure) = maxwellParentOpenGraphSum m L s z R Q := by
  have h := maxwell_finite_affine_determinant_wick (maxwellParentOpenBase m s R Q)
    (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s z)
  have he : (fun ω => maxwellParentBorderedCutoff hm L (maxwellGaussianSeed L ω) s z R Q)
      =ᵐ[maxwellGaussianMeasure]
      (fun ω => (maxwellFiniteAffineMatrix (maxwellParentOpenBase m s R Q)
        (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s z) ω).det) := by
    filter_upwards [maxwell_parent_open_matrix_affine hm hL s z R Q] with ω hω
    exact congrArg Matrix.det hω
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

/-- Away from a zero, the same polynomial bordered source exhibits
its retained closed determinant and its final ordinary free inverse.
The preceding Wick identity does not require this auxiliary unit premise. -/
theorem maxwell_parent_open_closed_factor {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (hu : IsUnit (1 + (Complex.I * z) •
      (maxwellDiracCutoffMatrix hm L x (maxwellFullSpinCutoff s)).submatrix
        (maxwellParentCutoffEquiv s) (maxwellParentCutoffEquiv s))) :
    maxwellParentBorderedCutoff hm L x s z R Q =
      maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) z *
        (R * ((1 + (Complex.I * z) •
          (maxwellDiracCutoffMatrix hm L x (maxwellFullSpinCutoff s)).submatrix
            (maxwellParentCutoffEquiv s) (maxwellParentCutoffEquiv s))⁻¹ *
          maxwellParentFreeInverse m s) * Q).det := by
  letI := hu.invertible
  have hd : (1 + (Complex.I * z) •
      (maxwellDiracCutoffMatrix hm L x (maxwellFullSpinCutoff s)).submatrix
        (maxwellParentCutoffEquiv s) (maxwellParentCutoffEquiv s)).det =
      maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) z := by
    simpa only [maxwell_parent_interaction_eq_cutoff hm hL] using
      maxwell_parent_relative_det_eq_cutoff hm hL x s z
  unfold maxwellParentBorderedCutoff
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hd]
  simp [Matrix.mul_assoc]

/-- At zero charge every open path is free. This is the complete
zero-vertex source contribution, with all endpoint antisymmetrization. -/
theorem maxwell_parent_open_zero {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    maxwellParentBorderedCutoff hm L x s 0 R Q =
      (R * maxwellParentFreeInverse m s * Q).det := by
  simp [maxwellParentBorderedCutoff, Matrix.det_fromBlocks_one₁₁, Matrix.mul_assoc]

theorem maxwell_parent_open_graph_zero {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    maxwellParentOpenGraphSum m L s 0 R Q =
      (R * maxwellParentFreeInverse m s * Q).det := by
  have h := (maxwell_parent_open_graph_identity hm hL s 0 R Q).2
  simpa only [maxwell_parent_open_zero, integral_const, measureReal_univ_eq_one,
    one_smul] using h.symm

def maxwellParentOpenKernel {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) :
    Matrix (MaxwellParentIndex s) (MaxwellParentIndex s) ℂ :=
  (maxwellDiracCutoffMatrix hm L x (maxwellFullSpinCutoff s)).submatrix
    (maxwellParentCutoffEquiv s) (maxwellParentCutoffEquiv s)

def maxwellParentOpenGenerator {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) :
    Matrix (MaxwellParentIndex s) (MaxwellParentIndex s) ℂ :=
  Complex.I • maxwellParentOpenKernel hm L x s

def maxwellParentOpenPolynomial {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    Polynomial ℂ :=
  (UV.FormalBordered.borderedPolynomial (maxwellParentOpenGenerator hm L x s)
    R (maxwellParentFreeInverse m s * Q)).det

/-- This is the literal finite parent source polynomial at every
charge. No interacting invertibility premise is introduced. -/
theorem maxwell_parent_open_polynomial_eval {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    (maxwellParentOpenPolynomial hm L x s R Q).eval z =
      maxwellParentBorderedCutoff hm L x s z R Q := by
  simpa only [maxwellParentOpenPolynomial, maxwellParentOpenGenerator,
    maxwellParentOpenKernel, maxwellParentBorderedCutoff, smul_smul,
    mul_comm z Complex.I] using
      UV.FormalBordered.bordered_polynomial_det_eval
        (maxwellParentOpenGenerator hm L x s) R (maxwellParentFreeInverse m s * Q) z

theorem maxwell_parent_open_generator_power {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (k : ℕ) :
    (-maxwellParentOpenGenerator hm L x s) ^ k =
      (-Complex.I) ^ k • (maxwellParentOpenKernel hm L x s) ^ k := by
  simp only [maxwellParentOpenGenerator, ← neg_smul, smul_pow]

omit [Fintype r] [DecidableEq r] in
/-- The open-chain phase is exactly `(-i)^k`, and the last free
`S*Q` factor remains outside the k interaction vertices. -/
theorem maxwell_parent_open_chain_coefficient {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (k : ℕ) :
    UV.FormalBordered.coefficientMatrix k
      (UV.FormalBordered.openChains (maxwellParentOpenGenerator hm L x s)
        R (maxwellParentFreeInverse m s * Q)) =
      (-Complex.I) ^ k •
        (R * (maxwellParentOpenKernel hm L x s) ^ k * maxwellParentFreeInverse m s * Q) := by
  rw [UV.FormalBordered.coefficient_open_chains,
    maxwell_parent_open_generator_power, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype r] [DecidableEq r] in
/-- Exact ordered Fourier-spin carrier words for each open chain,
with the phase and terminal ordinary free inverse retained. -/
theorem maxwell_parent_open_chain_paths {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (k : ℕ) (a b : r) :
    UV.FormalBordered.coefficientMatrix k
      (UV.FormalBordered.openChains (maxwellParentOpenGenerator hm L x s)
        R (maxwellParentFreeInverse m s * Q)) a b =
      (-Complex.I) ^ k *
        ∑ q : Fin (k + 1) → MaxwellParentIndex s,
          R a (q 0) *
            (∏ v : Fin k, maxwellParentOpenKernel hm L x s (q v.castSucc) (q v.succ)) *
              (maxwellParentFreeInverse m s * Q) (q (Fin.last k)) b := by
  rw [maxwell_parent_open_chain_coefficient, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simpa only [Matrix.mul_assoc] using
    UV.FormalBordered.matrix_power_open_paths (maxwellParentOpenKernel hm L x s)
      R (maxwellParentFreeInverse m s * Q) k a b

set_option maxHeartbeats 800000 in
/-- Pointwise closed/open coefficient identity for the actual
cutoff source. All factors use the same coefficient sample `x`.
Taking a Gaussian expectation must keep the product together so
that Wick contractions may join different components. -/
theorem maxwell_parent_open_polynomial_coefficient {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (k : ℕ) :
    (maxwellParentOpenPolynomial hm L x s R Q).coeff k =
      ∑ p ∈ Finset.antidiagonal k,
        PowerSeries.coeff p.1
          (UV.FormalBordered.affinePencil (maxwellParentOpenGenerator hm L x s)).det *
          (∑ σ : Equiv.Perm r, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset r) p.2,
              ∏ i : r,
                ((-Complex.I) ^ (lengths i) •
                  (R * (maxwellParentOpenKernel hm L x s) ^ (lengths i) *
                    maxwellParentFreeInverse m s * Q)) (σ i) i) := by
  rw [maxwellParentOpenPolynomial, UV.FormalBordered.bordered_polynomial_coefficient]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.sum_congr rfl
  intro lengths _
  apply Finset.prod_congr rfl
  intro i _
  rw [maxwell_parent_open_generator_power, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

def maxwellFixedModeReadout (s : Finset MaxwellMomentum)
    (left : r → MaxwellParentIndex s) : Matrix r (MaxwellParentIndex s) ℂ :=
  fun a i => if left a = i then 1 else 0

def maxwellFixedModeInjection (s : Finset MaxwellMomentum)
    (right : r → MaxwellParentIndex s) : Matrix (MaxwellParentIndex s) r ℂ :=
  fun i b => if i = right b then 1 else 0

omit [Fintype r] [DecidableEq r] in
/-- The last free factor has the fixed incoming momentum, but its
carrier spin is still the spin at the final interaction vertex. -/
theorem maxwell_fixed_mode_terminal_endpoint (m : ℝ) (s : Finset MaxwellMomentum)
    (right : r → MaxwellParentIndex s) (i : MaxwellParentIndex s) (b : r) :
    (maxwellParentFreeInverse m s * maxwellFixedModeInjection s right) i b =
      if i.2 = (right b).2 then
        freeDiracPropagator m (maxwellMomentum i.2.val) i.1 (right b).1 else 0 := by
  simp [Matrix.mul_apply, maxwellFixedModeInjection, mul_ite,
    maxwellParentFreeInverse, Matrix.blockDiagonal_apply]

omit [Fintype r] [DecidableEq r] in
theorem maxwell_fixed_mode_free_endpoint (m : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (a b : r) :
    (maxwellFixedModeReadout s left * maxwellParentFreeInverse m s *
      maxwellFixedModeInjection s right) a b =
      if (left a).2 = (right b).2 then
        freeDiracPropagator m (maxwellMomentum (left a).2.val) (left a).1 (right b).1
      else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [maxwellFixedModeReadout, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact maxwell_fixed_mode_terminal_endpoint m s right (left a) b

/-- Fixed external Fourier-spin modes give the exact free propagator
minor, including zero-vertex paths. The momenta are fixed data of the
source rather than unbounded coefficients hidden in an estimate. -/
theorem maxwell_fixed_mode_open_zero {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) :
    maxwellParentBorderedCutoff hm L x s 0
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right) =
      Matrix.det (fun a b : r =>
        if (left a).2 = (right b).2 then
          freeDiracPropagator m (maxwellMomentum (left a).2.val) (left a).1 (right b).1
        else 0) := by
  rw [maxwell_parent_open_zero]
  congr 1
  ext a b
  exact maxwell_fixed_mode_free_endpoint m s left right a b

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Open Maxwell graph audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_normal_bordered_parent_pushforward,
    `UV.ExpandedFredholm.maxwell_parent_open_matrix_affine,
    `UV.ExpandedFredholm.maxwell_parent_open_graph_identity,
    `UV.ExpandedFredholm.maxwell_parent_open_closed_factor,
    `UV.ExpandedFredholm.maxwell_parent_open_zero,
    `UV.ExpandedFredholm.maxwell_parent_open_graph_zero,
    `UV.ExpandedFredholm.maxwell_parent_open_polynomial_eval,
    `UV.ExpandedFredholm.maxwell_parent_open_generator_power,
    `UV.ExpandedFredholm.maxwell_parent_open_chain_coefficient,
    `UV.ExpandedFredholm.maxwell_parent_open_chain_paths,
    `UV.ExpandedFredholm.maxwell_parent_open_polynomial_coefficient,
    `UV.ExpandedFredholm.maxwell_fixed_mode_terminal_endpoint,
    `UV.ExpandedFredholm.maxwell_fixed_mode_free_endpoint,
    `UV.ExpandedFredholm.maxwell_fixed_mode_open_zero]
  for name in roots do
    unless env.contains name do throwError "Missing open Maxwell graph root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved open Maxwell graph axiom {dependency}"
  Lean.logInfo m!"Open Maxwell graph roots passed: {roots.size}"
  Lean.logInfo m!"Open Maxwell graph namespace audit passed: {names.length}"
  Lean.logInfo m!"Open Maxwell graph transitive axioms: {state.axioms.toList}"
