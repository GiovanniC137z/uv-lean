import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Lean.Util.CollectAxioms

/-! Formal open chains for a literal bordered determinant.

The inverse below is constructed coefficient by coefficient in a
formal series ring. No matrix inverse is evaluated at an interacting
charge. The closed determinant remains present, and the coefficient
of order zero on every open chain is the actual free endpoint `R*B`.
In the Maxwell specialization `B` is the literal `S*Q` endpoint.
-/

noncomputable section
open Matrix Finset

namespace UV.FormalBordered

variable {R : Type*} [CommRing R]
variable {n m l e : Type*}

def constantMatrix (A : Matrix n m R) : Matrix n m (PowerSeries R) :=
  A.map PowerSeries.C

def coefficientMatrix (k : ℕ) (A : Matrix n m (PowerSeries R)) : Matrix n m R :=
  fun i j => PowerSeries.coeff k (A i j)

@[simp] theorem coefficient_matrix_add (k : ℕ) (A B : Matrix n m (PowerSeries R)) :
    coefficientMatrix k (A + B) = coefficientMatrix k A + coefficientMatrix k B := by
  ext i j
  exact map_add (PowerSeries.coeff k) _ _

@[simp] theorem coefficient_matrix_X_zero (A : Matrix n m (PowerSeries R)) :
    coefficientMatrix 0 ((PowerSeries.X : PowerSeries R) • A) = 0 := by
  ext i j
  exact PowerSeries.coeff_zero_X_mul _

@[simp] theorem coefficient_matrix_X_succ (k : ℕ) (A : Matrix n m (PowerSeries R)) :
    coefficientMatrix (k + 1) ((PowerSeries.X : PowerSeries R) • A) =
      coefficientMatrix k A := by
  ext i j
  exact PowerSeries.coeff_succ_X_mul k _

@[simp] theorem coefficient_constant_left [Fintype m] (k : ℕ)
    (A : Matrix n m R) (B : Matrix m l (PowerSeries R)) :
    coefficientMatrix k (constantMatrix A * B) = A * coefficientMatrix k B := by
  ext i j
  simp only [coefficientMatrix, constantMatrix, Matrix.mul_apply, Matrix.map_apply,
    map_sum, PowerSeries.coeff_C_mul]

@[simp] theorem coefficient_constant_right [Fintype m] (k : ℕ)
    (A : Matrix n m (PowerSeries R)) (B : Matrix m l R) :
    coefficientMatrix k (A * constantMatrix B) = coefficientMatrix k A * B := by
  ext i j
  simp only [coefficientMatrix, constantMatrix, Matrix.mul_apply, Matrix.map_apply,
    map_sum, PowerSeries.coeff_mul_C]

variable [Fintype n] [DecidableEq n]

omit [Fintype n] in
@[simp] theorem coefficient_matrix_one_zero :
    coefficientMatrix 0 (1 : Matrix n n (PowerSeries R)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [coefficientMatrix, Matrix.one_apply, h, PowerSeries.coeff_one]

omit [Fintype n] in
@[simp] theorem coefficient_matrix_one_succ (k : ℕ) :
    coefficientMatrix (k + 1) (1 : Matrix n n (PowerSeries R)) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [coefficientMatrix, Matrix.one_apply, h, PowerSeries.coeff_one]

def affinePencil (A : Matrix n n R) : Matrix n n (PowerSeries R) :=
  1 + (PowerSeries.X : PowerSeries R) • constantMatrix A

def geometricInverse (A : Matrix n n R) : Matrix n n (PowerSeries R) :=
  fun i j => PowerSeries.mk fun k => ((-A) ^ k) i j

@[simp] theorem coefficient_geometric_inverse (A : Matrix n n R) (k : ℕ) :
    coefficientMatrix k (geometricInverse A) = (-A) ^ k := by
  ext i j
  exact PowerSeries.coeff_mk _ _

/-- The geometric series is a right inverse of the actual formal
affine matrix, by the recurrence for successive coefficients. -/
theorem affine_mul_geometric (A : Matrix n n R) :
    affinePencil A * geometricInverse A = 1 := by
  rw [affinePencil, add_mul, one_mul, Matrix.smul_mul]
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro k
  change coefficientMatrix k
    (geometricInverse A + (PowerSeries.X : PowerSeries R) •
      (constantMatrix A * geometricInverse A)) i j =
    coefficientMatrix k (1 : Matrix n n (PowerSeries R)) i j
  have h : coefficientMatrix k
      (geometricInverse A + (PowerSeries.X : PowerSeries R) •
        (constantMatrix A * geometricInverse A)) =
      coefficientMatrix k (1 : Matrix n n (PowerSeries R)) := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [coefficient_matrix_add, coefficient_matrix_X_succ,
        coefficient_constant_left, coefficient_geometric_inverse,
        coefficient_matrix_one_succ]
      rw [pow_succ', neg_mul, neg_add_cancel]
  exact congrArg (fun M => M i j) h

theorem geometric_mul_affine (A : Matrix n n R) :
    geometricInverse A * affinePencil A = 1 := by
  rw [affinePencil, mul_add, mul_one, Matrix.mul_smul]
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro k
  change coefficientMatrix k
    (geometricInverse A + (PowerSeries.X : PowerSeries R) •
      (geometricInverse A * constantMatrix A)) i j =
    coefficientMatrix k (1 : Matrix n n (PowerSeries R)) i j
  have h : coefficientMatrix k
      (geometricInverse A + (PowerSeries.X : PowerSeries R) •
        (geometricInverse A * constantMatrix A)) =
      coefficientMatrix k (1 : Matrix n n (PowerSeries R)) := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [coefficient_matrix_add, coefficient_matrix_X_succ,
        coefficient_constant_right, coefficient_geometric_inverse,
        coefficient_matrix_one_succ]
      rw [pow_succ, mul_neg, neg_add_cancel]
  exact congrArg (fun M => M i j) h

def openChains (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) : Matrix e e (PowerSeries R) :=
  constantMatrix readout * geometricInverse A * constantMatrix endpoint

/-- Each open line ends in the supplied endpoint, which is `S*Q`
in the physical parent specialization. -/
theorem coefficient_open_chains (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) (k : ℕ) :
    coefficientMatrix k (openChains A readout endpoint) =
      readout * (-A) ^ k * endpoint := by
  rw [openChains, coefficient_constant_right, coefficient_constant_left,
    coefficient_geometric_inverse]

/-- The zero-vertex open line is the free `R*B` contraction. -/
theorem coefficient_open_chains_zero (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) :
    coefficientMatrix 0 (openChains A readout endpoint) = readout * endpoint := by
  rw [coefficient_open_chains, pow_zero, Matrix.mul_one]

/-- A matrix-power open chain is an exact sum over ordered carrier
words. Both boundary factors stay outside the ordered interaction
vertices; repeated carrier labels are allowed. -/
theorem matrix_power_open_paths (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) (k : ℕ) (a b : e) :
    (readout * A ^ k * endpoint) a b =
      ∑ q : Fin (k + 1) → n,
        readout a (q 0) *
          (∏ v : Fin k, A (q v.castSucc) (q v.succ)) *
            endpoint (q (Fin.last k)) b := by
  induction k generalizing readout with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, Fin.prod_univ_zero, mul_one,
      Fin.last_zero, Matrix.mul_apply]
    simpa using ((Equiv.funUnique (Fin 1) n).sum_comp
      (fun i => readout a i * endpoint i b)).symm
  | succ k ih =>
    rw [pow_succ', ← Matrix.mul_assoc, ih]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [← (Fin.consEquiv (fun _ : Fin (k + 2) => n)).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro q _
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
      Fin.castSucc_zero, Fin.castSucc_succ, ← Fin.succ_last,
      Fin.cons_zero, Fin.cons_succ, mul_assoc]

variable [Fintype e] [DecidableEq e]

def borderedMatrix (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) : Matrix (n ⊕ e) (n ⊕ e) (PowerSeries R) :=
  Matrix.fromBlocks (affinePencil A) (constantMatrix endpoint) (-constantMatrix readout) 0

/-- The literal bordered determinant is the retained closed
determinant times the determinant of all open chains, as a formal
identity. It does not assert invertibility after evaluating a charge. -/
theorem bordered_determinant_identity (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) :
    (borderedMatrix A readout endpoint).det =
      (affinePencil A).det * (openChains A readout endpoint).det := by
  letI : Invertible (affinePencil A) :=
    ⟨geometricInverse A, geometric_mul_affine A, affine_mul_geometric A⟩
  have h := Matrix.det_fromBlocks₁₁ (affinePencil A) (constantMatrix endpoint)
    (-constantMatrix readout) (0 : Matrix e e (PowerSeries R))
  change (borderedMatrix A readout endpoint).det =
    (affinePencil A).det *
      (0 - (-constantMatrix readout) * geometricInverse A * constantMatrix endpoint).det at h
  simpa only [zero_sub, Matrix.neg_mul, neg_neg, openChains] using h

/-- Exact finite convolution of the closed determinant coefficients
and the open determinant coefficients. -/
theorem bordered_coefficient_convolution (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) (k : ℕ) :
    PowerSeries.coeff k (borderedMatrix A readout endpoint).det =
      ∑ p ∈ Finset.antidiagonal k,
        PowerSeries.coeff p.1 (affinePencil A).det *
          PowerSeries.coeff p.2 (openChains A readout endpoint).det := by
  rw [bordered_determinant_identity, PowerSeries.coeff_mul]

/-- All open-chain length allocations occur once. Length zero is
allowed separately on every path, including mixed free/active terms. -/
theorem open_determinant_coefficient (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) (k : ℕ) :
    PowerSeries.coeff k (openChains A readout endpoint).det =
      ∑ σ : Equiv.Perm e, ((Equiv.Perm.sign σ : ℤ) : R) *
        ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset e) k,
          ∏ i : e, (readout * (-A) ^ (lengths i) * endpoint) (σ i) i := by
  rw [Matrix.det_apply', map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hsign : ((Equiv.Perm.sign σ : ℤ) : PowerSeries R) =
      PowerSeries.C ((Equiv.Perm.sign σ : ℤ) : R) := by simp
  rw [hsign, PowerSeries.coeff_C_mul, PowerSeries.coeff_prod]
  congr 1
  apply Finset.sum_congr rfl
  intro lengths _
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (fun M => M (σ i) i)
    (coefficient_open_chains A readout endpoint (lengths i))

/-- Every source coefficient has its closed part, its permutation
sign, and its complete finite allocation of open-chain lengths. -/
theorem bordered_coefficient_closed_and_chains (A : Matrix n n R)
    (readout : Matrix e n R) (endpoint : Matrix n e R) (k : ℕ) :
    PowerSeries.coeff k (borderedMatrix A readout endpoint).det =
      ∑ p ∈ Finset.antidiagonal k,
        PowerSeries.coeff p.1 (affinePencil A).det *
          (∑ σ : Equiv.Perm e, ((Equiv.Perm.sign σ : ℤ) : R) *
            ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset e) p.2,
              ∏ i : e, (readout * (-A) ^ (lengths i) * endpoint) (σ i) i) := by
  rw [bordered_coefficient_convolution]
  apply Finset.sum_congr rfl
  intro p _
  rw [open_determinant_coefficient]

/-- The finite polynomial whose evaluations are the literal charged
block. Its embedding into formal series will be used only for
coefficient identities. -/
def affinePolynomial (A : Matrix n n R) : Matrix n n (Polynomial R) :=
  1 + (Polynomial.X : Polynomial R) • A.map Polynomial.C

def borderedPolynomial (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) : Matrix (n ⊕ e) (n ⊕ e) (Polynomial R) :=
  Matrix.fromBlocks (affinePolynomial A) (endpoint.map Polynomial.C)
    (-(readout.map Polynomial.C)) 0

theorem affine_polynomial_eval (A : Matrix n n R) (z : R) :
    (Polynomial.evalRingHom z).mapMatrix (affinePolynomial A) = 1 + z • A := by
  ext i j
  by_cases h : i = j <;>
    simp [affinePolynomial, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, h] <;> exact mul_comm _ _

theorem bordered_polynomial_eval (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) (z : R) :
    (Polynomial.evalRingHom z).mapMatrix (borderedPolynomial A readout endpoint) =
      Matrix.fromBlocks (1 + z • A) endpoint (-readout) 0 := by
  ext i j
  rcases i with i | a <;> rcases j with j | b
  · exact congrArg (fun M => M i j) (affine_polynomial_eval A z)
  · simp [borderedPolynomial, RingHom.mapMatrix_apply, Matrix.map_apply]
  · simp [borderedPolynomial, RingHom.mapMatrix_apply, Matrix.map_apply]
  · simp [borderedPolynomial, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The polynomial determinant evaluates to the actual bordered
source at every charge, including a zero of the charged determinant. -/
theorem bordered_polynomial_det_eval (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) (z : R) :
    ((borderedPolynomial A readout endpoint).det).eval z =
      (Matrix.fromBlocks (1 + z • A) endpoint (-readout) 0).det := by
  change (Polynomial.evalRingHom z) ((borderedPolynomial A readout endpoint).det) = _
  rw [RingHom.map_det, bordered_polynomial_eval]

theorem affine_polynomial_series (A : Matrix n n R) :
    Polynomial.coeToPowerSeries.ringHom.mapMatrix (affinePolynomial A) = affinePencil A := by
  ext i j
  by_cases h : i = j <;>
    simp [affinePolynomial, affinePencil, constantMatrix, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, h] <;> exact mul_comm _ _

theorem bordered_polynomial_series (A : Matrix n n R) (readout : Matrix e n R)
    (endpoint : Matrix n e R) :
    Polynomial.coeToPowerSeries.ringHom.mapMatrix (borderedPolynomial A readout endpoint) =
      borderedMatrix A readout endpoint := by
  apply Matrix.ext
  intro i j
  rcases i with i | a <;> rcases j with j | b
  · exact congrArg (fun M => M i j) (affine_polynomial_series A)
  · simp [borderedPolynomial, borderedMatrix, constantMatrix,
      RingHom.mapMatrix_apply, Matrix.map_apply]
  · simp [borderedPolynomial, borderedMatrix, constantMatrix,
      RingHom.mapMatrix_apply, Matrix.map_apply]
  · simp [borderedPolynomial, borderedMatrix, constantMatrix,
      RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The same finite closed/open convolution is the coefficient of
the literal source polynomial, rather than only an identity in an
unrelated formal model. -/
theorem bordered_polynomial_coefficient (A : Matrix n n R)
    (readout : Matrix e n R) (endpoint : Matrix n e R) (k : ℕ) :
    ((borderedPolynomial A readout endpoint).det).coeff k =
      ∑ p ∈ Finset.antidiagonal k,
        PowerSeries.coeff p.1 (affinePencil A).det *
          (∑ σ : Equiv.Perm e, ((Equiv.Perm.sign σ : ℤ) : R) *
            ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset e) p.2,
              ∏ i : e, (readout * (-A) ^ (lengths i) * endpoint) (σ i) i) := by
  have hseries : (((borderedPolynomial A readout endpoint).det) : PowerSeries R) =
      (borderedMatrix A readout endpoint).det := by
    change Polynomial.coeToPowerSeries.ringHom
      ((borderedPolynomial A readout endpoint).det) = _
    rw [RingHom.map_det, bordered_polynomial_series]
  calc
    _ = PowerSeries.coeff k
        (((borderedPolynomial A readout endpoint).det) : PowerSeries R) := by simp
    _ = PowerSeries.coeff k (borderedMatrix A readout endpoint).det :=
      congrArg (PowerSeries.coeff k) hseries
    _ = _ := bordered_coefficient_closed_and_chains A readout endpoint k

end UV.FormalBordered

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Formal bordered-series audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.FormalBordered.coefficient_geometric_inverse,
    `UV.FormalBordered.affine_mul_geometric,
    `UV.FormalBordered.geometric_mul_affine,
    `UV.FormalBordered.coefficient_open_chains,
    `UV.FormalBordered.coefficient_open_chains_zero,
    `UV.FormalBordered.matrix_power_open_paths,
    `UV.FormalBordered.bordered_determinant_identity,
    `UV.FormalBordered.bordered_coefficient_convolution,
    `UV.FormalBordered.open_determinant_coefficient,
    `UV.FormalBordered.bordered_coefficient_closed_and_chains,
    `UV.FormalBordered.bordered_polynomial_det_eval,
    `UV.FormalBordered.bordered_polynomial_series,
    `UV.FormalBordered.bordered_polynomial_coefficient]
  for name in roots do
    unless env.contains name do throwError "Missing formal bordered-series root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.FormalBordered).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionBorderedFormalSeries." then
      some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved formal bordered-series axiom {dependency}"
  Lean.logInfo m!"Formal bordered-series roots passed: {roots.size}"
  Lean.logInfo m!"Formal bordered-series namespace audit passed: {names.length}"
  Lean.logInfo m!"Formal bordered-series transitive axioms: {state.axioms.toList}"
