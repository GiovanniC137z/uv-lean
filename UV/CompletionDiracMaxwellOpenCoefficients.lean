import UV.CompletionDiracMaxwellOpenIncidence
import UV.CompletionBorderedOrderedCoefficients
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Util.CollectAxioms

/-! Exact active-path allocation of the literal finite Maxwell source.

The coefficient identity is pointwise in one field sample. Zero-length
paths retain their ordinary free endpoint factors. Every positive-length
path is expanded into its ordered carrier word, with the final S*Q still
present. No expectation is factored and no interacting inverse is used.
-/

noncomputable section
open Matrix MeasureTheory

namespace UV.ExpandedFredholm

variable {r : Type*} [Fintype r] [DecidableEq r]

abbrev maxwellOpenActivePaths (lengths : r → ℕ) := {i : r // lengths i ≠ 0}

def maxwellOpenFreePathFactor (m : ℝ) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ)
    (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (σ : Equiv.Perm r) (lengths : r → ℕ) : ℂ :=
  ∏ i : {i : r // lengths i = 0},
    (R * maxwellParentFreeInverse m s * Q) (σ i.val) i.val

def maxwellOpenActiveWord {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ)
    (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (σ : Equiv.Perm r) (lengths : r → ℕ)
    (i : maxwellOpenActivePaths lengths)
    (word : Fin (lengths i.val + 1) → MaxwellParentIndex s) : ℂ :=
  (-Complex.I) ^ lengths i.val *
    (R (σ i.val) (word 0) *
      (∏ v : Fin (lengths i.val),
        maxwellParentOpenKernel hm L x s (word v.castSucc) (word v.succ)) *
      (maxwellParentFreeInverse m s * Q) (word (Fin.last (lengths i.val))) i.val)

omit [DecidableEq r] in
def maxwellOpenAllocatedWords {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ)
    (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (σ : Equiv.Perm r) (lengths : r → ℕ) : ℂ := by
  classical
  exact maxwellOpenFreePathFactor m s R Q σ lengths *
    ∑ words : ∀ i : maxwellOpenActivePaths lengths,
        Fin (lengths i.val + 1) → MaxwellParentIndex s,
      ∏ i : maxwellOpenActivePaths lengths,
        maxwellOpenActiveWord hm L x s R Q σ lengths i (words i)

/-- An arbitrary allocation of source order is split exactly into
free paths and simultaneous active carrier words. The product of sums
is distributed before any Gaussian expectation. -/
theorem maxwell_open_active_allocation {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ)
    (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (σ : Equiv.Perm r) (lengths : r → ℕ) :
    (∏ i : r,
      (R * (-maxwellParentOpenGenerator hm L x s) ^ lengths i *
        (maxwellParentFreeInverse m s * Q)) (σ i) i) =
      maxwellOpenAllocatedWords hm L x s R Q σ lengths := by
  classical
  let F := fun i : r =>
    (R * (-maxwellParentOpenGenerator hm L x s) ^ lengths i *
      (maxwellParentFreeInverse m s * Q)) (σ i) i
  change (∏ i : r, F i) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : r => lengths i = 0) F]
  unfold maxwellOpenAllocatedWords
  apply congrArg₂ (fun a b : ℂ => a * b)
  · unfold maxwellOpenFreePathFactor
    apply Finset.prod_congr rfl
    intro i _
    simp only [F, i.property, pow_zero, Matrix.mul_assoc, Matrix.one_mul]
  · change (∏ i : maxwellOpenActivePaths lengths, F i.val) = _
    have hp (i : maxwellOpenActivePaths lengths) :
        F i.val = ∑ word : Fin (lengths i.val + 1) → MaxwellParentIndex s,
          maxwellOpenActiveWord hm L x s R Q σ lengths i word := by
      have h := maxwell_parent_open_chain_paths hm L x s R Q
        (lengths i.val) (σ i.val) i.val
      rw [UV.FormalBordered.coefficient_open_chains] at h
      change F i.val = _ at h
      rw [h, Finset.mul_sum]
      rfl
    simp_rw [hp]
    exact Fintype.prod_sum _

def maxwellOpenClosedWord {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (j : ℕ)
    (q : Fin j → MaxwellParentIndex s) (τ : Equiv.Perm (Fin j)) : ℂ :=
  ((Equiv.Perm.sign τ : ℤ) : ℂ) *
    (Complex.I ^ j * ∏ v : Fin j,
      maxwellParentOpenKernel hm L x s (q (τ v)) (q v))

/-- The actual coefficient contains the exact closed factorial,
the actual signs and phases, and every mixed free/active allocation.
Every factor on the right uses the same field x. -/
theorem maxwell_parent_open_coefficient_allocated {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ)
    (Q : Matrix (MaxwellParentIndex s) r ℂ) (k : ℕ) :
    (maxwellParentOpenPolynomial hm L x s R Q).coeff k =
      ∑ p ∈ Finset.antidiagonal k,
        ((p.1.factorial : ℂ)⁻¹ *
          ∑ q : Fin p.1 → MaxwellParentIndex s,
            ∑ τ : Equiv.Perm (Fin p.1), maxwellOpenClosedWord hm L x s p.1 q τ) *
          (∑ σ : Equiv.Perm r, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset r) p.2,
              maxwellOpenAllocatedWords hm L x s R Q σ lengths) := by
  rw [maxwellParentOpenPolynomial,
    UV.FormalBordered.bordered_polynomial_closed_permutation_coefficient]
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg₂ (fun a b : ℂ => a * b)
  · apply congrArg (fun a : ℂ => (p.1.factorial : ℂ)⁻¹ * a)
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro τ _
    simp only [maxwellParentOpenGenerator, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, maxwellOpenClosedWord]
  · apply Finset.sum_congr rfl
    intro σ _
    congr 1
    apply Finset.sum_congr rfl
    intro lengths _
    exact maxwell_open_active_allocation hm L x s R Q σ lengths

omit [DecidableEq r] in
/-- The active incidence count excludes precisely the free paths.
No relation between the vertex and line counts is assumed. -/
theorem maxwell_open_active_incidence_cardinality (lengths : r → ℕ) (j : ℕ) :
    Fintype.card
        (Fin j ⊕ (Σ i : maxwellOpenActivePaths lengths, Fin (lengths i.val))) =
      Fintype.card
        (Fin j ⊕ (Σ i : maxwellOpenActivePaths lengths, Fin (lengths i.val - 1))) +
        Fintype.card (maxwellOpenActivePaths lengths) := by
  have hlength (i : maxwellOpenActivePaths lengths) :
      lengths i.val - 1 + 1 = lengths i.val :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr i.property)
  have h := maxwell_path_family_cardinality
    (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1)
  simp only [hlength] at h
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

def maxwellCarrierPathWord {n : Type*} {d : ℕ} (q : Fin d → n) (a b : n) :
    Fin (d + 2) → n :=
  Fin.cons a (Fin.snoc q b)

/-- The positive matrix power has only its internal carrier indices
summed. Its two endpoint indices are fixed. -/
theorem maxwell_matrix_power_positive_paths {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (d : ℕ) (a b : n) :
    (A ^ (d + 1)) a b =
      ∑ q : Fin d → n, ∏ v : Fin (d + 1),
        A (maxwellCarrierPathWord q a b v.castSucc)
          (maxwellCarrierPathWord q a b v.succ) := by
  induction d generalizing a with
  | zero =>
    simp [maxwellCarrierPathWord, Fin.snoc_zero]
  | succ d ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => n)).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro q _
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, maxwellCarrierPathWord,
      ← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ,
      Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ]

omit [Fintype r] [DecidableEq r] in
/-- The literal final free inverse fixes the incoming momentum and
leaves exactly the terminal spin sum. No free denominator is dropped. -/
theorem maxwell_fixed_endpoint_matrix (m : ℝ) (s : Finset MaxwellMomentum)
    (A : Matrix (MaxwellParentIndex s) (MaxwellParentIndex s) ℂ)
    (left right : r → MaxwellParentIndex s) (a b : r) :
    (maxwellFixedModeReadout s left * A * maxwellParentFreeInverse m s *
      maxwellFixedModeInjection s right) a b =
      ∑ β : Fin 4, A (left a) (β, (right b).2) *
        freeDiracPropagator m (maxwellMomentum (right b).2.val) β (right b).1 := by
  classical
  calc
    _ = ∑ i : MaxwellParentIndex s, A (left a) i *
        (maxwellParentFreeInverse m s * maxwellFixedModeInjection s right) i b := by
      rw [Matrix.mul_assoc _ (maxwellParentFreeInverse m s), Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      simp [Matrix.mul_apply, maxwellFixedModeReadout, ite_mul]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro β _
      simp [maxwell_fixed_mode_terminal_endpoint, mul_ite]

omit [Fintype r] [DecidableEq r] in
/-- A fixed-mode positive open path has d internal momenta, d+1
interaction vertices, and the explicit terminal free propagator.
The only remaining endpoint sum is the four-dimensional spin sum. -/
theorem maxwell_fixed_positive_chain {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (d : ℕ) (a b : r) :
    (maxwellFixedModeReadout s left * (maxwellParentOpenKernel hm L x s) ^ (d + 1) *
      maxwellParentFreeInverse m s * maxwellFixedModeInjection s right) a b =
      ∑ β : Fin 4, ∑ q : Fin d → MaxwellParentIndex s,
        (∏ v : Fin (d + 1), maxwellParentOpenKernel hm L x s
          (maxwellCarrierPathWord q (left a) (β, (right b).2) v.castSucc)
          (maxwellCarrierPathWord q (left a) (β, (right b).2) v.succ)) *
          freeDiracPropagator m (maxwellMomentum (right b).2.val) β (right b).1 := by
  rw [maxwell_fixed_endpoint_matrix]
  simp_rw [maxwell_matrix_power_positive_paths, Finset.sum_mul]

abbrev maxwellOpenInternalAssignment (s : Finset MaxwellMomentum) (lengths : r → ℕ)
    (i : maxwellOpenActivePaths lengths) :=
  Fin 4 × (Fin (lengths i.val - 1) → MaxwellParentIndex s)

def maxwellOpenFixedActiveWord {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (i : maxwellOpenActivePaths lengths) (u : maxwellOpenInternalAssignment s lengths i) : ℂ :=
  (-Complex.I) ^ lengths i.val *
    ((∏ v : Fin (lengths i.val - 1 + 1), maxwellParentOpenKernel hm L x s
      (maxwellCarrierPathWord u.2 (left (σ i.val)) (u.1, (right i.val).2) v.castSucc)
      (maxwellCarrierPathWord u.2 (left (σ i.val)) (u.1, (right i.val).2) v.succ)) *
      freeDiracPropagator m (maxwellMomentum (right i.val).2.val) u.1 (right i.val).1)

omit [DecidableEq r] in
def maxwellOpenFixedAllocatedWords {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ) : ℂ := by
  classical
  exact maxwellOpenFreePathFactor m s (maxwellFixedModeReadout s left)
    (maxwellFixedModeInjection s right) σ lengths *
      ∑ u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i,
        ∏ i : maxwellOpenActivePaths lengths,
          maxwellOpenFixedActiveWord hm L x s left right σ lengths i (u i)

/-- The active allocation now sums only internal Fourier-spin labels
and terminal spins. Every external momentum is fixed by the actual
selector and final free propagator, rather than stipulated as routing data. -/
theorem maxwell_open_fixed_allocation {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ) :
    maxwellOpenAllocatedWords hm L x s
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right) σ lengths =
      maxwellOpenFixedAllocatedWords hm L x s left right σ lengths := by
  classical
  rw [← maxwell_open_active_allocation]
  let R := maxwellFixedModeReadout s left
  let Q := maxwellFixedModeInjection s right
  let F := fun i : r =>
    (R * (-maxwellParentOpenGenerator hm L x s) ^ lengths i *
      (maxwellParentFreeInverse m s * Q)) (σ i) i
  change (∏ i : r, F i) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : r => lengths i = 0) F]
  unfold maxwellOpenFixedAllocatedWords
  apply congrArg₂ (fun a b : ℂ => a * b)
  · unfold maxwellOpenFreePathFactor
    apply Finset.prod_congr rfl
    intro i _
    simp only [F, i.property, pow_zero, R, Q, Matrix.mul_assoc, Matrix.one_mul]
  · change (∏ i : maxwellOpenActivePaths lengths, F i.val) = _
    have hp (i : maxwellOpenActivePaths lengths) :
        F i.val = ∑ u : maxwellOpenInternalAssignment s lengths i,
          maxwellOpenFixedActiveWord hm L x s left right σ lengths i u := by
      let d := lengths i.val - 1
      have hd : d + 1 = lengths i.val :=
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr i.property)
      have hphase : F i.val = (-Complex.I) ^ lengths i.val *
          (R * (maxwellParentOpenKernel hm L x s) ^ lengths i.val *
            maxwellParentFreeInverse m s * Q) (σ i.val) i.val := by
        dsimp only [F]
        rw [maxwell_parent_open_generator_power, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        simp only [Matrix.mul_assoc]
      have hchain :
          (R * (maxwellParentOpenKernel hm L x s) ^ lengths i.val *
            maxwellParentFreeInverse m s * Q) (σ i.val) i.val =
            ∑ β : Fin 4, ∑ q : Fin d → MaxwellParentIndex s,
              (∏ v : Fin (d + 1), maxwellParentOpenKernel hm L x s
                (maxwellCarrierPathWord q (left (σ i.val)) (β, (right i.val).2) v.castSucc)
                (maxwellCarrierPathWord q (left (σ i.val)) (β, (right i.val).2) v.succ)) *
                freeDiracPropagator m (maxwellMomentum (right i.val).2.val) β (right i.val).1 := by
        calc
          _ = (R * (maxwellParentOpenKernel hm L x s) ^ (d + 1) *
              maxwellParentFreeInverse m s * Q) (σ i.val) i.val := by rw [hd]
          _ = _ := maxwell_fixed_positive_chain hm L x s left right d (σ i.val) i.val
      rw [hphase, hchain]
      change _ = ∑ u : Fin 4 × (Fin d → MaxwellParentIndex s), _
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum, maxwellOpenFixedActiveWord, d]
    simp_rw [hp]
    exact Fintype.prod_sum _

/-- Literal bordered Taylor coefficients with fixed-mode endpoint
reductions and all mixed zero-length factors already performed. -/
theorem maxwell_parent_fixed_open_coefficient_allocated {m : ℝ}
    (hm : 0 < m) (L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (k : ℕ) :
    (maxwellParentOpenPolynomial hm L x s
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right)).coeff k =
      ∑ p ∈ Finset.antidiagonal k,
        ((p.1.factorial : ℂ)⁻¹ *
          ∑ q : Fin p.1 → MaxwellParentIndex s,
            ∑ τ : Equiv.Perm (Fin p.1), maxwellOpenClosedWord hm L x s p.1 q τ) *
          (∑ σ : Equiv.Perm r, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset r) p.2,
              maxwellOpenFixedAllocatedWords hm L x s left right σ lengths) := by
  rw [maxwell_parent_open_coefficient_allocated]
  simp_rw [maxwell_open_fixed_allocation]

abbrev MaxwellOpenLineIndex (j : ℕ) (lengths : r → ℕ) :=
  Fin j ⊕ (Σ i : maxwellOpenActivePaths lengths, Fin (lengths i.val - 1))

abbrev MaxwellOpenVertexIndex (j : ℕ) (lengths : r → ℕ) :=
  Fin j ⊕ (Σ i : maxwellOpenActivePaths lengths, Fin (lengths i.val - 1 + 1))

def maxwellOpenLineAssignment (s : Finset MaxwellMomentum) (j : ℕ) (lengths : r → ℕ)
    (q : Fin j → MaxwellParentIndex s)
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i) :
    MaxwellOpenLineIndex j lengths → MaxwellParentIndex s :=
  Sum.elim q (fun v => (u v.1).2 v.2)

def maxwellOpenIncomingIndex (s : Finset MaxwellMomentum) (j : ℕ) (lengths : r → ℕ)
    (q : Fin j → MaxwellParentIndex s)
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (right : r → MaxwellParentIndex s) : MaxwellOpenVertexIndex j lengths → MaxwellParentIndex s :=
  fun v => Sum.elim (maxwellOpenLineAssignment s j lengths q u)
    (fun i => ((u i).1, (right i.val).2))
    (maxwellClosedPathsIncoming (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) v)

def maxwellOpenOutgoingIndex (s : Finset MaxwellMomentum) (j : ℕ) (lengths : r → ℕ)
    (q : Fin j → MaxwellParentIndex s)
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (left : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (τ : Equiv.Perm (Fin j)) :
    MaxwellOpenVertexIndex j lengths → MaxwellParentIndex s :=
  fun v => Sum.elim (maxwellOpenLineAssignment s j lengths q u)
    (fun i => left (σ i.val))
    (maxwellClosedPathsOutgoing
      (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) τ v)

omit [Fintype r] [DecidableEq r] in
private theorem maxwell_open_incoming_index_closed (s : Finset MaxwellMomentum)
    (j : ℕ) (lengths : r → ℕ) (q : Fin j → MaxwellParentIndex s)
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (right : r → MaxwellParentIndex s) (c : Fin j) :
    maxwellOpenIncomingIndex s j lengths q u right (Sum.inl c) = q c := by
  simp [maxwellOpenIncomingIndex, maxwellOpenLineAssignment]

omit [Fintype r] [DecidableEq r] in
private theorem maxwell_open_outgoing_index_closed (s : Finset MaxwellMomentum)
    (j : ℕ) (lengths : r → ℕ) (q : Fin j → MaxwellParentIndex s)
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (left : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (τ : Equiv.Perm (Fin j)) (c : Fin j) :
    maxwellOpenOutgoingIndex s j lengths q u left σ τ (Sum.inl c) = q (τ c) := by
  simp [maxwellOpenOutgoingIndex, maxwellOpenLineAssignment]

omit [Fintype r] [DecidableEq r] in
private theorem maxwell_open_incoming_index_path (s : Finset MaxwellMomentum)
    (j : ℕ) (lengths : r → ℕ) (q : Fin j → MaxwellParentIndex s)
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r)
    (i : maxwellOpenActivePaths lengths) (v : Fin (lengths i.val - 1 + 1)) :
    maxwellOpenIncomingIndex s j lengths q u right (Sum.inr ⟨i, v⟩) =
      maxwellCarrierPathWord (u i).2 (left (σ i.val)) ((u i).1, (right i.val).2) v.succ := by
  refine Fin.lastCases ?_ (fun t => ?_) v
  · simp [maxwellOpenIncomingIndex, maxwellOpenLineAssignment, maxwellCarrierPathWord]
  · simp [maxwellOpenIncomingIndex, maxwellOpenLineAssignment, maxwellCarrierPathWord]

omit [Fintype r] [DecidableEq r] in
private theorem maxwell_open_outgoing_index_path (s : Finset MaxwellMomentum)
    (j : ℕ) (lengths : r → ℕ) (q : Fin j → MaxwellParentIndex s)
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (τ : Equiv.Perm (Fin j))
    (i : maxwellOpenActivePaths lengths) (v : Fin (lengths i.val - 1 + 1)) :
    maxwellOpenOutgoingIndex s j lengths q u left σ τ (Sum.inr ⟨i, v⟩) =
      maxwellCarrierPathWord (u i).2 (left (σ i.val)) ((u i).1, (right i.val).2) v.castSucc := by
  refine Fin.cases ?_ (fun t => ?_) v
  · simp [maxwellOpenOutgoingIndex, maxwellOpenLineAssignment, maxwellCarrierPathWord]
  · simp [maxwellOpenOutgoingIndex, maxwellOpenLineAssignment, maxwellCarrierPathWord,
      Fin.castSucc_succ]

def maxwellOpenAssignedSourceProduct {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (j : ℕ) (q : Fin j → MaxwellParentIndex s) (τ : Equiv.Perm (Fin j))
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (K₀ : ℂ) : ℂ :=
  K₀ * maxwellOpenClosedWord hm L x s j q τ *
    maxwellOpenFreePathFactor m s (maxwellFixedModeReadout s left)
      (maxwellFixedModeInjection s right) σ lengths *
    ∏ i : maxwellOpenActivePaths lengths,
      maxwellOpenFixedActiveWord hm L x s left right σ lengths i (u i)

def maxwellOpenAssignedConstant (m : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (j : ℕ) (τ : Equiv.Perm (Fin j))
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (K₀ : ℂ) : ℂ :=
  K₀ * (((Equiv.Perm.sign τ : ℤ) : ℂ) * Complex.I ^ j) *
    maxwellOpenFreePathFactor m s (maxwellFixedModeReadout s left)
      (maxwellFixedModeInjection s right) σ lengths *
    ∏ i : maxwellOpenActivePaths lengths, (-Complex.I) ^ lengths i.val *
      freeDiracPropagator m (maxwellMomentum (right i.val).2.val) (u i).1 (right i.val).1

omit [DecidableEq r] in
/-- All deterministic signs, phases and free endpoint factors are
separated from one actual closed/active vertex product in the same field.
The remaining constant has no dependence on depth L or internal momenta. -/
theorem maxwell_open_assigned_source_product {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (j : ℕ) (q : Fin j → MaxwellParentIndex s) (τ : Equiv.Perm (Fin j))
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (K₀ : ℂ) :
    maxwellOpenAssignedSourceProduct hm L x s left right σ lengths j q τ u K₀ =
      maxwellOpenAssignedConstant m s left right σ lengths j τ u K₀ *
        ∏ v : MaxwellOpenVertexIndex j lengths,
          maxwellParentOpenKernel hm L x s
            (maxwellOpenOutgoingIndex s j lengths q u left σ τ v)
            (maxwellOpenIncomingIndex s j lengths q u right v) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  simp only [maxwell_open_incoming_index_closed, maxwell_open_outgoing_index_closed,
    maxwell_open_incoming_index_path s j lengths q u left right σ,
    maxwell_open_outgoing_index_path s j lengths q u left right σ τ]
  simp only [maxwellOpenAssignedSourceProduct, maxwellOpenAssignedConstant,
    maxwellOpenClosedWord, maxwellOpenFixedActiveWord, Finset.prod_mul_distrib]
  ring

/-- The seed-coordinate law identifies every actual kernel entry
with the corresponding unsmoothed Maxwell linear vertex. -/
theorem maxwell_open_kernel_gaussian_entry {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (ω : MaxwellGaussianSample)
    (hx : ∀ p μ, maxwellTransverseCoefficientMap L p μ x =
      maxwellGaussianCoefficient p μ ω)
    (s : Finset MaxwellMomentum) (i j : MaxwellParentIndex s) :
    maxwellParentOpenKernel hm L x s i j =
      ∑ μ : Fin 4, maxwellDiracVertexCoefficient m L (i.2.val, i.1) (j.2.val, j.1) μ *
        maxwellGaussianCoefficient (i.2.val - j.2.val) μ ω := by
  rw [maxwellParentOpenKernel, Matrix.submatrix_apply, maxwell_dirac_cutoff_matrix_apply hm hL]
  change ((maxwellPoisson L i.2.val * maxwellPoisson L j.2.val : ℝ) : ℂ) *
      (∑ μ : Fin 4, maxwellTransverseCoefficientMap L (i.2.val - j.2.val) μ x *
        (freeDiracPropagator m (maxwellMomentum i.2.val) * euclideanGamma μ) i.1 j.1) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [hx]
  unfold maxwellDiracVertexCoefficient
  ring

def maxwellOpenCanonicalVertices (j : ℕ) (lengths : r → ℕ) :
    MaxwellOpenVertexIndex j lengths ≃
      Fin (Fintype.card (MaxwellOpenLineIndex j lengths) +
        Fintype.card (maxwellOpenActivePaths lengths)) :=
  maxwellPortVertexEnumeration
    (maxwellClosedPathsIncoming (C := Fin j)
      (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1))

def maxwellOpenAssignedIncidence (s : Finset MaxwellMomentum) (j : ℕ)
    (lengths : r → ℕ) (left right : r → MaxwellParentIndex s)
    (σ : Equiv.Perm r) (τ : Equiv.Perm (Fin j)) :
    MaxwellGraphIncidence (Fintype.card (MaxwellOpenLineIndex j lengths))
      (Fintype.card (maxwellOpenActivePaths lengths)) :=
  maxwellClosedPathsIncidence
    (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) τ
    (fun i => (right i.val).2.val) (fun i => (left (σ i.val)).2.val)

def maxwellOpenAssignedMatter (s : Finset MaxwellMomentum) (j : ℕ) (lengths : r → ℕ)
    (q : Fin j → MaxwellParentIndex s)
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i) :
    Fin (Fintype.card (MaxwellOpenLineIndex j lengths)) → MaxwellMomentum :=
  (fun v => (maxwellOpenLineAssignment s j lengths q u v).2.val) ∘
    (Fintype.equivFin (MaxwellOpenLineIndex j lengths)).symm

def maxwellOpenAssignedOutSpin (s : Finset MaxwellMomentum) (j : ℕ) (lengths : r → ℕ)
    (q : Fin j → MaxwellParentIndex s)
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (left : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (τ : Equiv.Perm (Fin j)) :
    Fin (Fintype.card (MaxwellOpenLineIndex j lengths) +
      Fintype.card (maxwellOpenActivePaths lengths)) → Fin 4 :=
  (fun v => (maxwellOpenOutgoingIndex s j lengths q u left σ τ v).1) ∘
    (maxwellOpenCanonicalVertices j lengths).symm

def maxwellOpenAssignedInSpin (s : Finset MaxwellMomentum) (j : ℕ) (lengths : r → ℕ)
    (q : Fin j → MaxwellParentIndex s)
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (right : r → MaxwellParentIndex s) :
    Fin (Fintype.card (MaxwellOpenLineIndex j lengths) +
      Fintype.card (maxwellOpenActivePaths lengths)) → Fin 4 :=
  (fun v => (maxwellOpenIncomingIndex s j lengths q u right v).1) ∘
    (maxwellOpenCanonicalVertices j lengths).symm

def maxwellOpenAssignedGaussianProduct (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (j : ℕ) (q : Fin j → MaxwellParentIndex s) (τ : Equiv.Perm (Fin j))
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (K₀ : ℂ) (ω : MaxwellGaussianSample) : ℂ :=
  maxwellGraphGaussianProduct (maxwellOpenAssignedIncidence s j lengths left right σ τ)
    m L (maxwellOpenAssignedConstant m s left right σ lengths j τ u K₀)
    (maxwellOpenAssignedMatter s j lengths q u)
    (maxwellOpenAssignedOutSpin s j lengths q u left σ τ)
    (maxwellOpenAssignedInSpin s j lengths q u right) ω

omit [DecidableEq r] in
/-- The literal source summand is the Gaussian product for the actual
constructed incidence almost everywhere, before any expectation.
Closed cycles and all active paths therefore share the same Wick list. -/
theorem maxwell_open_assigned_incidence_ae {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset MaxwellMomentum) (left right : r → MaxwellParentIndex s)
    (σ : Equiv.Perm r) (lengths : r → ℕ) (j : ℕ)
    (q : Fin j → MaxwellParentIndex s) (τ : Equiv.Perm (Fin j))
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (K₀ : ℂ) :
    (fun ω => maxwellOpenAssignedSourceProduct hm L (maxwellGaussianSeed L ω)
      s left right σ lengths j q τ u K₀) =ᵐ[maxwellGaussianMeasure]
      maxwellOpenAssignedGaussianProduct m L s left right σ lengths j q τ u K₀ := by
  filter_upwards [maxwell_gaussian_seed_transverse_coordinates hL] with ω hω
  rw [maxwell_open_assigned_source_product, maxwellOpenAssignedGaussianProduct,
    maxwellOpenAssignedIncidence, maxwellClosedPathsIncidence,
    maxwellOpenAssignedMatter, maxwellOpenAssignedOutSpin, maxwellOpenAssignedInSpin,
    maxwellOpenCanonicalVertices, maxwell_enumerated_gaussian_product]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  have ho :
      Sum.elim (fun w => (maxwellOpenLineAssignment s j lengths q u w).2.val)
        (fun i => (left (σ i.val)).2.val)
        (maxwellClosedPathsOutgoing
          (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) τ v) =
      (maxwellOpenOutgoingIndex s j lengths q u left σ τ v).2.val := by
    unfold maxwellOpenOutgoingIndex
    cases maxwellClosedPathsOutgoing
      (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) τ v <;> rfl
  have hi :
      Sum.elim (fun w => (maxwellOpenLineAssignment s j lengths q u w).2.val)
        (fun i => (right i.val).2.val)
        (maxwellClosedPathsIncoming
          (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) v) =
      (maxwellOpenIncomingIndex s j lengths q u right v).2.val := by
    unfold maxwellOpenIncomingIndex
    cases maxwellClosedPathsIncoming
      (fun i : maxwellOpenActivePaths lengths => lengths i.val - 1) v <;> rfl
  rw [maxwell_open_kernel_gaussian_entry hm hL _ ω hω]
  simp only [maxwellFiniteVertex, ho, hi]

def maxwellOpenAssignedWick (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (j : ℕ) (q : Fin j → MaxwellParentIndex s) (τ : Equiv.Perm (Fin j))
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (K₀ : ℂ) : ℂ :=
  let N := Fintype.card (MaxwellOpenLineIndex j lengths) +
    Fintype.card (maxwellOpenActivePaths lengths)
  ∑ μ : Fin N → Fin 4,
    ((UV.CurvatureWick.matchings (Finset.univ.toList : List (Fin N)).length
      (Finset.univ.toList : List (Fin N))).map fun P =>
      maxwellGraphPairingAmplitude (maxwellOpenAssignedIncidence s j lengths left right σ τ)
        m L (maxwellOpenAssignedConstant m s left right σ lengths j τ u K₀)
        (maxwellOpenAssignedOutSpin s j lengths q u left σ τ)
        (maxwellOpenAssignedInSpin s j lengths q u right) μ P
        (maxwellGraphRoutingOfMatter (maxwellOpenAssignedIncidence s j lengths left right σ τ)
          (maxwellOpenAssignedMatter s j lengths q u))).sum

omit [DecidableEq r] in
/-- Each actual closed/open coefficient summand has one exact joint
Wick expectation. The endpoint factors, phases, signs and positional
matching multiplicities are all retained in the physical amplitude. -/
theorem maxwell_open_assigned_source_wick {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset MaxwellMomentum) (left right : r → MaxwellParentIndex s)
    (σ : Equiv.Perm r) (lengths : r → ℕ) (j : ℕ)
    (q : Fin j → MaxwellParentIndex s) (τ : Equiv.Perm (Fin j))
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (K₀ : ℂ) :
    Integrable (fun ω => maxwellOpenAssignedSourceProduct hm L (maxwellGaussianSeed L ω)
      s left right σ lengths j q τ u K₀) maxwellGaussianMeasure ∧
      (∫ ω, maxwellOpenAssignedSourceProduct hm L (maxwellGaussianSeed L ω)
        s left right σ lengths j q τ u K₀ ∂maxwellGaussianMeasure) =
        maxwellOpenAssignedWick m L s left right σ lengths j q τ u K₀ := by
  have he := maxwell_open_assigned_incidence_ae hm hL s left right σ lengths j q τ u K₀
  have hw := maxwell_graph_incidence_joint_wick
    (maxwellOpenAssignedIncidence s j lengths left right σ τ) m L
    (maxwellOpenAssignedConstant m s left right σ lengths j τ u K₀)
    (maxwellOpenAssignedMatter s j lengths q u)
    (maxwellOpenAssignedOutSpin s j lengths q u left σ τ)
    (maxwellOpenAssignedInSpin s j lengths q u right)
  exact ⟨hw.1.congr he.symm, (integral_congr_ae he).trans hw.2⟩

/-- A bijection, not a counting hypothesis: closed and open internal
Fourier-spin assignments are exactly terminal spins, one spin per
internal charged line, and one momentum per internal charged line. -/
def maxwellOpenAssignmentEquiv (s : Finset MaxwellMomentum) (j : ℕ) (lengths : r → ℕ) :
    ((Fin j → MaxwellParentIndex s) ×
      (∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)) ≃
    ((maxwellOpenActivePaths lengths → Fin 4) ×
      ((MaxwellOpenLineIndex j lengths → Fin 4) × (MaxwellOpenLineIndex j lengths → s))) where
  toFun d :=
    (fun i => (d.2 i).1,
      (fun v => (maxwellOpenLineAssignment s j lengths d.1 d.2 v).1,
        fun v => (maxwellOpenLineAssignment s j lengths d.1 d.2 v).2))
  invFun d :=
    (fun c => (d.2.1 (Sum.inl c), d.2.2 (Sum.inl c)),
      fun i => (d.1 i, fun v => (d.2.1 (Sum.inr ⟨i, v⟩), d.2.2 (Sum.inr ⟨i, v⟩))))
  left_inv d := by
    rcases d with ⟨q, u⟩
    apply Prod.ext
    · funext c
      apply Prod.ext <;> rfl
    · funext i
      apply Prod.ext
      · rfl
      · funext v
        apply Prod.ext <;> rfl
  right_inv d := by
    rcases d with ⟨β, a, p⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext v
        cases v <;> rfl
      · funext v
        cases v <;> rfl

open scoped Classical in
/-- Exact finite reindexing carries no extra multiplicity or
automorphism factor. The closed factorial is already explicit in
the literal determinant coefficient. -/
theorem maxwell_open_assignment_sum (s : Finset MaxwellMomentum) (j : ℕ) (lengths : r → ℕ)
    (F : (Fin j → MaxwellParentIndex s) →
      (∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i) → ℂ) :
    (∑ q : Fin j → MaxwellParentIndex s,
      ∑ u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i,
        F q u) =
      ∑ β : maxwellOpenActivePaths lengths → Fin 4,
        ∑ a : MaxwellOpenLineIndex j lengths → Fin 4,
          ∑ p : MaxwellOpenLineIndex j lengths → s,
            F ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).1
              ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).2 := by
  classical
  calc
    _ = ∑ d : (Fin j → MaxwellParentIndex s) ×
        (∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i),
          F d.1 d.2 := (Fintype.sum_prod_type _).symm
    _ = ∑ d : (maxwellOpenActivePaths lengths → Fin 4) ×
        ((MaxwellOpenLineIndex j lengths → Fin 4) × (MaxwellOpenLineIndex j lengths → s)),
          F ((maxwellOpenAssignmentEquiv s j lengths).symm d).1
            ((maxwellOpenAssignmentEquiv s j lengths).symm d).2 :=
      ((maxwellOpenAssignmentEquiv s j lengths).symm.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro β _
      rw [Fintype.sum_prod_type]

omit [Fintype r] [DecidableEq r] in
theorem maxwell_open_assignment_line (s : Finset MaxwellMomentum) (j : ℕ) (lengths : r → ℕ)
    (β : maxwellOpenActivePaths lengths → Fin 4)
    (a : MaxwellOpenLineIndex j lengths → Fin 4) (p : MaxwellOpenLineIndex j lengths → s)
    (v : MaxwellOpenLineIndex j lengths) :
    maxwellOpenLineAssignment s j lengths
      ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).1
      ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).2 v = (a v, p v) := by
  cases v <;> rfl

omit [DecidableEq r] in
theorem maxwell_open_assignment_matter (s : Finset MaxwellMomentum) (j : ℕ) (lengths : r → ℕ)
    (β : maxwellOpenActivePaths lengths → Fin 4)
    (a : MaxwellOpenLineIndex j lengths → Fin 4) (p : MaxwellOpenLineIndex j lengths → s) :
    maxwellOpenAssignedMatter s j lengths
      ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).1
      ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).2 =
      (fun v => (p v).val) ∘ (Fintype.equivFin (MaxwellOpenLineIndex j lengths)).symm := by
  funext v
  simp only [maxwellOpenAssignedMatter, Function.comp_apply, maxwell_open_assignment_line]

omit [DecidableEq r] in
/-- After the exact assignment reindexing, the graph constant depends
only on fixed external data and the finite terminal spins. This is the
constant used when internal momenta vary in a routing sum. -/
theorem maxwell_open_assignment_constant (m : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (j : ℕ) (τ : Equiv.Perm (Fin j)) (β : maxwellOpenActivePaths lengths → Fin 4)
    (a : MaxwellOpenLineIndex j lengths → Fin 4) (p : MaxwellOpenLineIndex j lengths → s)
    (K₀ : ℂ) :
    maxwellOpenAssignedConstant m s left right σ lengths j τ
      ((maxwellOpenAssignmentEquiv s j lengths).symm (β, (a, p))).2 K₀ =
      K₀ * (((Equiv.Perm.sign τ : ℤ) : ℂ) * Complex.I ^ j) *
        maxwellOpenFreePathFactor m s (maxwellFixedModeReadout s left)
          (maxwellFixedModeInjection s right) σ lengths *
        ∏ i : maxwellOpenActivePaths lengths, (-Complex.I) ^ lengths i.val *
          freeDiracPropagator m (maxwellMomentum (right i.val).2.val) (β i) (right i.val).1 := rfl

/-- Fully distributed finite coefficient identity. The only factorial
is the proved closed ordered-word factorial; each active path is ordered. -/
theorem maxwell_parent_fixed_open_coefficient_assigned {m : ℝ}
    (hm : 0 < m) (L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (k : ℕ) :
    (maxwellParentOpenPolynomial hm L x s
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right)).coeff k =
      ∑ p ∈ Finset.antidiagonal k, ∑ σ : Equiv.Perm r,
        ∑ lengths ∈ Finset.finsuppAntidiag (Finset.univ : Finset r) p.2,
          ∑ u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i,
            ∑ q : Fin p.1 → MaxwellParentIndex s, ∑ τ : Equiv.Perm (Fin p.1),
              maxwellOpenAssignedSourceProduct hm L x s left right σ lengths p.1 q τ u
                ((p.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) := by
  rw [maxwell_parent_fixed_open_coefficient_allocated]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro lengths _
  rw [maxwellOpenFixedAllocatedWords, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro τ _
  unfold maxwellOpenAssignedSourceProduct
  ring

abbrev MaxwellOpenCoefficientIndex (s : Finset MaxwellMomentum) (k : ℕ) :=
  Σ p : ↥(Finset.antidiagonal k), Σ _σ : Equiv.Perm r,
    Σ lengths : ↥(Finset.finsuppAntidiag (Finset.univ : Finset r) p.val.2),
      (∀ i : maxwellOpenActivePaths lengths.val, maxwellOpenInternalAssignment s lengths.val i) ×
        ((Fin p.val.1 → MaxwellParentIndex s) × Equiv.Perm (Fin p.val.1))

def maxwellOpenCoefficientSourceTerm {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (k : ℕ)
    (d : MaxwellOpenCoefficientIndex (r := r) s k) : ℂ :=
  match d with
  | ⟨p, σ, lengths, u, q, τ⟩ =>
    maxwellOpenAssignedSourceProduct hm L x s left right σ lengths.val p.val.1 q τ u
      ((p.val.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ))

def maxwellOpenCoefficientWickTerm (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (k : ℕ)
    (d : MaxwellOpenCoefficientIndex (r := r) s k) : ℂ :=
  match d with
  | ⟨p, σ, lengths, u, q, τ⟩ =>
    maxwellOpenAssignedWick m L s left right σ lengths.val p.val.1 q τ u
      ((p.val.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ))

/-- The dependent finite index retains every actual coefficient
choice exactly once and supports a single finite-sum integral step. -/
theorem maxwell_parent_fixed_open_coefficient_indexed {m : ℝ}
    (hm : 0 < m) (L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (k : ℕ) :
    (maxwellParentOpenPolynomial hm L x s
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right)).coeff k =
      ∑ d : MaxwellOpenCoefficientIndex (r := r) s k,
        maxwellOpenCoefficientSourceTerm hm L x s left right k d := by
  rw [maxwell_parent_fixed_open_coefficient_assigned]
  simp only [maxwellOpenCoefficientSourceTerm, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.sum_attach]
  rfl

/-- The expected literal finite coefficient is exactly the sum of
the actual common-incidence Wick amplitudes. This is one finite sum
of integrable whole products; no independence between components is used. -/
theorem maxwell_parent_fixed_open_coefficient_wick {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (k : ℕ) :
    Integrable (fun ω => (maxwellParentOpenPolynomial hm L (maxwellGaussianSeed L ω) s
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right)).coeff k)
        maxwellGaussianMeasure ∧
      (∫ ω, (maxwellParentOpenPolynomial hm L (maxwellGaussianSeed L ω) s
        (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right)).coeff k
        ∂maxwellGaussianMeasure) =
        ∑ d : MaxwellOpenCoefficientIndex (r := r) s k,
          maxwellOpenCoefficientWickTerm m L s left right k d := by
  have hi (d : MaxwellOpenCoefficientIndex (r := r) s k) :
      Integrable (fun ω => maxwellOpenCoefficientSourceTerm hm L (maxwellGaussianSeed L ω)
        s left right k d) maxwellGaussianMeasure := by
    rcases d with ⟨p, σ, lengths, u, q, τ⟩
    exact (maxwell_open_assigned_source_wick hm hL s left right σ lengths.val
      p.val.1 q τ u ((p.val.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ))).1
  have he (d : MaxwellOpenCoefficientIndex (r := r) s k) :
      (∫ ω, maxwellOpenCoefficientSourceTerm hm L (maxwellGaussianSeed L ω)
        s left right k d ∂maxwellGaussianMeasure) =
        maxwellOpenCoefficientWickTerm m L s left right k d := by
    rcases d with ⟨p, σ, lengths, u, q, τ⟩
    exact (maxwell_open_assigned_source_wick hm hL s left right σ lengths.val
      p.val.1 q τ u ((p.val.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ))).2
  have hfun : (fun ω => (maxwellParentOpenPolynomial hm L (maxwellGaussianSeed L ω) s
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right)).coeff k) =
      fun ω => ∑ d : MaxwellOpenCoefficientIndex (r := r) s k,
        maxwellOpenCoefficientSourceTerm hm L (maxwellGaussianSeed L ω) s left right k d := by
    funext ω
    exact maxwell_parent_fixed_open_coefficient_indexed hm L (maxwellGaussianSeed L ω)
      s left right k
  rw [hfun]
  refine ⟨integrable_finset_sum _ (fun d _ => hi d), ?_⟩
  rw [integral_finset_sum _ (fun d _ => hi d)]
  exact Finset.sum_congr rfl fun d _ => he d

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Open coefficient allocation audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_open_active_allocation,
    `UV.ExpandedFredholm.maxwell_parent_open_coefficient_allocated,
    `UV.ExpandedFredholm.maxwell_open_active_incidence_cardinality,
    `UV.ExpandedFredholm.maxwell_matrix_power_positive_paths,
    `UV.ExpandedFredholm.maxwell_fixed_endpoint_matrix,
    `UV.ExpandedFredholm.maxwell_fixed_positive_chain,
    `UV.ExpandedFredholm.maxwell_open_fixed_allocation,
    `UV.ExpandedFredholm.maxwell_parent_fixed_open_coefficient_allocated,
    `UV.ExpandedFredholm.maxwell_open_assigned_source_product,
    `UV.ExpandedFredholm.maxwell_open_kernel_gaussian_entry,
    `UV.ExpandedFredholm.maxwell_open_assigned_incidence_ae,
    `UV.ExpandedFredholm.maxwell_open_assigned_source_wick,
    `UV.ExpandedFredholm.maxwell_open_assignment_sum,
    `UV.ExpandedFredholm.maxwell_open_assignment_line,
    `UV.ExpandedFredholm.maxwell_open_assignment_matter,
    `UV.ExpandedFredholm.maxwell_open_assignment_constant,
    `UV.ExpandedFredholm.maxwell_parent_fixed_open_coefficient_assigned,
    `UV.ExpandedFredholm.maxwell_parent_fixed_open_coefficient_indexed,
    `UV.ExpandedFredholm.maxwell_parent_fixed_open_coefficient_wick]
  for name in roots do
    unless env.contains name do throwError "Missing open coefficient allocation root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved open coefficient allocation axiom {dependency}"
  Lean.logInfo m!"Open coefficient allocation roots passed: {roots.size}"
  Lean.logInfo m!"Open coefficient allocation namespace audit passed: {names.length}"
  Lean.logInfo m!"Open coefficient allocation transitive axioms: {state.axioms.toList}"
