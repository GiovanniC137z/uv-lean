import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Positive-degree nilpotence in the actual exterior algebra on finitely
many complex Grassmann generators.  The scalar body is the canonical
augmentation algebra homomorphism.  Nilpotence follows from degree growth
and finite-dimensional alternating dependence, and is never an assumption. -/

noncomputable section
open scoped BigOperators

namespace UV

abbrev FiniteExteriorAlgebra (n : ℕ) := ExteriorAlgebra ℂ (Fin n → ℂ)

def finiteExteriorBody (n : ℕ) : FiniteExteriorAlgebra n →ₐ[ℂ] ℂ :=
  ExteriorAlgebra.algebraMapInv

/-- Elements whose monomials have degree at least `r`. -/
def finiteExteriorDegree (n r : ℕ) : Submodule ℂ (FiniteExteriorAlgebra n) :=
  ⨆ k : ℕ, ⨆ (_hk : r ≤ k), ExteriorAlgebra.exteriorPower ℂ k (Fin n → ℂ)

theorem finiteExterior_homogeneous_le_degree (n k r : ℕ) (hrk : r ≤ k) :
    ExteriorAlgebra.exteriorPower ℂ k (Fin n → ℂ) ≤ finiteExteriorDegree n r :=
  le_iSup_of_le k (le_iSup_of_le hrk le_rfl)

theorem finiteExteriorDegree_antitone (n : ℕ) {r s : ℕ} (hrs : r ≤ s) :
    finiteExteriorDegree n s ≤ finiteExteriorDegree n r := by
  refine iSup_le fun k => iSup_le fun hsk => ?_
  exact finiteExterior_homogeneous_le_degree n k r (hrs.trans hsk)

theorem finiteExteriorDegree_mul_le (n r s : ℕ) :
    finiteExteriorDegree n r * finiteExteriorDegree n s ≤
      finiteExteriorDegree n (r + s) := by
  unfold finiteExteriorDegree
  simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun k => iSup_le fun hrk => iSup_le fun l => iSup_le fun hsl => ?_
  change (LinearMap.range (ExteriorAlgebra.ι ℂ :
    (Fin n → ℂ) →ₗ[ℂ] FiniteExteriorAlgebra n)) ^ k * _ ^ l ≤ _
  rw [← pow_add]
  exact le_iSup_of_le (k + l) (le_iSup_of_le (Nat.add_le_add hrk hsl) le_rfl)

theorem finiteExterior_mul_mem_degree {n r s : ℕ} {x y : FiniteExteriorAlgebra n}
    (hx : x ∈ finiteExteriorDegree n r) (hy : y ∈ finiteExteriorDegree n s) :
    x * y ∈ finiteExteriorDegree n (r + s) :=
  finiteExteriorDegree_mul_le n r s (Submodule.mul_mem_mul hx hy)

theorem finiteExterior_scalar_mem_degree_zero (n : ℕ) (c : ℂ) :
    algebraMap ℂ (FiniteExteriorAlgebra n) c ∈ finiteExteriorDegree n 0 := by
  apply finiteExterior_homogeneous_le_degree n 0 0 le_rfl
  change algebraMap ℂ (FiniteExteriorAlgebra n) c ∈ _ ^ (0 : ℕ)
  rw [pow_zero, Submodule.mem_one]
  exact ⟨c, rfl⟩

theorem finiteExterior_generator_mem_degree_one (n : ℕ) (v : Fin n → ℂ) :
    ExteriorAlgebra.ι ℂ v ∈ finiteExteriorDegree n 1 := by
  apply finiteExterior_homogeneous_le_degree n 1 1 le_rfl
  change ExteriorAlgebra.ι ℂ v ∈ _ ^ (1 : ℕ)
  rw [pow_one]
  exact LinearMap.mem_range_self _ _

theorem finiteExterior_mem_degree_zero {n : ℕ} (x : FiniteExteriorAlgebra n) :
    x ∈ finiteExteriorDegree n 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => exact finiteExterior_scalar_mem_degree_zero n c
  | ι v =>
      exact finiteExteriorDegree_antitone n (Nat.zero_le 1)
        (finiteExterior_generator_mem_degree_one n v)
  | mul x y hx hy => exact finiteExterior_mul_mem_degree (n := n) (r := 0) (s := 0) hx hy
  | add x y hx hy => exact (finiteExteriorDegree n 0).add_mem hx hy

@[simp] theorem finiteExteriorBody_scalar (n : ℕ) (c : ℂ) :
    finiteExteriorBody n (algebraMap ℂ (FiniteExteriorAlgebra n) c) = c :=
  ExteriorAlgebra.algebraMap_leftInverse (Fin n → ℂ) c

@[simp] theorem finiteExteriorBody_generator (n : ℕ) (v : Fin n → ℂ) :
    finiteExteriorBody n (ExteriorAlgebra.ι ℂ v) = 0 := by
  simp [finiteExteriorBody, ExteriorAlgebra.algebraMapInv]

theorem finiteExterior_positivePart_mem_degree_one {n : ℕ}
    (x : FiniteExteriorAlgebra n) :
    x - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x) ∈
      finiteExteriorDegree n 1 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => simp
  | ι v => simpa using finiteExterior_generator_mem_degree_one n v
  | mul x y hx hy =>
      have h1 := finiteExterior_mul_mem_degree (n := n) (r := 1) (s := 0)
        hx (finiteExterior_mem_degree_zero y)
      have h2 := finiteExterior_mul_mem_degree (n := n) (r := 0) (s := 1)
        (finiteExterior_scalar_mem_degree_zero n (finiteExteriorBody n x)) hy
      have hid :
          x * y - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n (x * y)) =
          (x - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x)) * y +
          algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x) *
            (y - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n y)) := by
        simp only [map_mul]
        noncomm_ring
      rw [hid]
      exact (finiteExteriorDegree n 1).add_mem h1 h2
  | add x y hx hy =>
      have hid :
          x + y - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n (x + y)) =
          (x - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x)) +
          (y - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n y)) := by
        simp only [map_add]
        abel
      rw [hid]
      exact (finiteExteriorDegree n 1).add_mem hx hy

theorem finiteExterior_body_zero_mem_degree_one {n : ℕ}
    {x : FiniteExteriorAlgebra n} (hx : finiteExteriorBody n x = 0) :
    x ∈ finiteExteriorDegree n 1 := by
  simpa only [hx, map_zero, sub_zero] using finiteExterior_positivePart_mem_degree_one x

theorem finiteExterior_ιMulti_eq_zero_of_large_degree (n k : ℕ) (hnk : n < k)
    (v : Fin k → (Fin n → ℂ)) : ExteriorAlgebra.ιMulti ℂ k v = 0 := by
  apply AlternatingMap.map_linearDependent
  intro hlin
  have hdim := hlin.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fin_fun] at hdim
  omega

theorem finiteExterior_homogeneous_eq_bot (n k : ℕ) (hnk : n < k) :
    ExteriorAlgebra.exteriorPower ℂ k (Fin n → ℂ) = ⊥ := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro x ⟨v, rfl⟩
  exact finiteExterior_ιMulti_eq_zero_of_large_degree n k hnk v

theorem finiteExteriorDegree_above_eq_bot (n r : ℕ) (hnr : n < r) :
    finiteExteriorDegree n r = ⊥ := by
  apply le_antisymm _ bot_le
  refine iSup_le fun k => iSup_le fun hrk => ?_
  rw [finiteExterior_homogeneous_eq_bot n k (hnr.trans_le hrk)]

theorem finiteExterior_pow_mem_degree {n : ℕ} {x : FiniteExteriorAlgebra n}
    (hx : x ∈ finiteExteriorDegree n 1) (k : ℕ) :
    x ^ k ∈ finiteExteriorDegree n k := by
  induction k with
  | zero =>
      simpa only [pow_zero, map_one] using finiteExterior_scalar_mem_degree_zero n 1
  | succ k ih =>
      rw [pow_succ]
      exact finiteExterior_mul_mem_degree (n := n) (r := k) (s := 1) ih hx

/-- The explicit nilpotence bound for an arbitrary element with zero scalar body. -/
theorem finiteExterior_body_zero_pow {n : ℕ} {x : FiniteExteriorAlgebra n}
    (hx : finiteExteriorBody n x = 0) : x ^ (n + 1) = 0 := by
  have hp := finiteExterior_pow_mem_degree (finiteExterior_body_zero_mem_degree_one hx) (n + 1)
  rw [finiteExteriorDegree_above_eq_bot n (n + 1) (Nat.lt_succ_self n)] at hp
  exact hp

theorem finiteExterior_body_zero_isNilpotent {n : ℕ} {x : FiniteExteriorAlgebra n}
    (hx : finiteExteriorBody n x = 0) : IsNilpotent x :=
  ⟨n + 1, finiteExterior_body_zero_pow hx⟩

theorem finiteExterior_positivePart_pow {n : ℕ} (x : FiniteExteriorAlgebra n) :
    (x - algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x)) ^ (n + 1) = 0 := by
  apply finiteExterior_body_zero_pow
  simp

theorem finiteExterior_normalized_body_zero {n : ℕ} {x : FiniteExteriorAlgebra n}
    {c : ℂ} (hc : c ≠ 0) (hbody : finiteExteriorBody n x = c) :
    finiteExteriorBody n (algebraMap ℂ (FiniteExteriorAlgebra n) c⁻¹ * x - 1) = 0 := by
  simp [hbody, hc]

theorem finiteExterior_normalized_pow {n : ℕ} {x : FiniteExteriorAlgebra n}
    {c : ℂ} (hc : c ≠ 0) (hbody : finiteExteriorBody n x = c) :
    (algebraMap ℂ (FiniteExteriorAlgebra n) c⁻¹ * x - 1) ^ (n + 1) = 0 :=
  finiteExterior_body_zero_pow (finiteExterior_normalized_body_zero hc hbody)

/-- A nonzero scalar body suffices for invertibility in the actual algebra. -/
theorem finiteExterior_isUnit_of_body_ne_zero {n : ℕ} {x : FiniteExteriorAlgebra n}
    (hx : finiteExteriorBody n x ≠ 0) : IsUnit x := by
  have hnil := finiteExterior_body_zero_isNilpotent
    (finiteExterior_normalized_body_zero hx rfl)
  have hu : IsUnit (algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x)⁻¹ * x) := by
    simpa only [sub_add_cancel] using hnil.isUnit_add_one
  have hs : IsUnit (algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x)) :=
    (isUnit_iff_ne_zero.mpr hx).map (algebraMap ℂ (FiniteExteriorAlgebra n))
  have heq : algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x) *
      (algebraMap ℂ (FiniteExteriorAlgebra n) (finiteExteriorBody n x)⁻¹ * x) = x := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hx, map_one, one_mul]
  rw [← heq]
  exact hs.mul hu

end UV
