import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card

/-! Jordan–Wigner signs on finite fermion occupations in a linearly ordered
mode set. Toggling a mode changes exactly the signs of the modes above it. -/

namespace UV.ThermalPair.Occupation
open scoped ComplexConjugate

variable {ι : Type*} [LinearOrder ι]

/-- Sign acquired by moving the selected mode past the occupied lower modes. -/
def parity (i : ι) (S : Finset ι) : ℝ := (-1 : ℝ)^(S.filter (· < i)).card

def sign (i : ι) (S : Finset ι) : ℂ := (parity i S : ℂ)

def toggle (i : ι) (S : Finset ι) := if i ∈ S then S.erase i else insert i S

@[simp] theorem mem_toggle_same (i : ι) (S : Finset ι) : i ∈ toggle i S ↔ i ∉ S := by
  by_cases hi : i ∈ S <;> simp [toggle,hi]

@[simp] theorem mem_toggle_other {i j : ι} {S : Finset ι} (hij : i ≠ j) :
    j ∈ toggle i S ↔ j ∈ S := by
  by_cases hi : i ∈ S <;> simp [toggle,hi,hij.symm]

@[simp] theorem toggle_self (i : ι) (S : Finset ι) : toggle i (toggle i S) = S := by
  ext x
  by_cases h : i=x
  · subst x; simp
  · simp [mem_toggle_other h]

theorem toggle_comm (i j : ι) (S : Finset ι) :
    toggle i (toggle j S) = toggle j (toggle i S) := by
  by_cases hij : i=j
  · subst j; rfl
  ext x
  by_cases hi : i=x
  · subst x; simp [Ne.symm hij]
  by_cases hj : j=x
  · subst x; simp [hij]
  simp [hi,hj]

@[simp] theorem parity_sq (i : ι) (S : Finset ι) : parity i S^2=1 := by
  rw [parity, ←pow_mul, Nat.mul_comm, pow_mul,neg_one_sq,one_pow]

@[simp] theorem parity_mul_self (i : ι) (S : Finset ι) : parity i S * parity i S=1 := by
  rw [←sq,parity_sq]

@[simp] theorem abs_parity (i : ι) (S : Finset ι) : |parity i S|=1 := by simp [parity]

@[simp] theorem parity_insert_self (i : ι) (S : Finset ι) :
    parity i (insert i S) = parity i S := by
  simp [parity,Finset.filter_insert]

@[simp] theorem parity_erase_self (i : ι) (S : Finset ι) :
    parity i (S.erase i) = parity i S := by
  by_cases hi : i ∈ S
  · simpa [Finset.insert_erase hi] using (parity_insert_self i (S.erase i)).symm
  · simp [Finset.erase_eq_of_notMem hi]

private theorem parity_insert_new {i j : ι} {S : Finset ι} (hj : j ∉ S) :
    parity i (insert j S) = if j < i then -parity i S else parity i S := by
  have fresh : j ∉ S.filter (· < i) := fun h => hj (Finset.mem_filter.mp h).1
  by_cases h : j < i <;> simp [parity,Finset.filter_insert,h,fresh,pow_succ]

/-- This rule is independent of whether the toggle creates or removes j. -/
theorem parity_toggle (i j : ι) (S : Finset ι) :
    parity i (toggle j S) = if j < i then -parity i S else parity i S := by
  by_cases hj : j ∈ S
  · rw [toggle,if_pos hj]
    have h := parity_insert_new (i := i) (j := j) (S := S.erase j) (Finset.notMem_erase j S)
    rw [Finset.insert_erase hj] at h
    by_cases lt : j < i
    · rw [if_pos lt] at h ⊢
      rw [h,neg_neg]
    · rw [if_neg lt] at h ⊢
      exact h.symm
  · simpa only [toggle,if_neg hj] using (parity_insert_new (i := i) hj)

@[simp] theorem parity_toggle_self (i : ι) (S : Finset ι) : parity i (toggle i S)=parity i S := by
  simp [parity_toggle]

theorem parity_toggle_comm_sign {i j : ι} {S : Finset ι} (hij : i ≠ j) :
    parity i S * parity j (toggle i S) = -(parity j S * parity i (toggle j S)) := by
  rcases lt_or_gt_of_ne hij with h|h
  · simp only [parity_toggle,if_pos h,if_neg h.not_gt]; ring
  · simp only [parity_toggle,if_pos h,if_neg h.not_gt]; ring

@[simp] theorem norm_sign (i : ι) (S : Finset ι) : ‖sign i S‖=1 := by
  simp [sign,Real.norm_eq_abs]

@[simp] theorem sign_conj (i : ι) (S : Finset ι) : conj (sign i S)=sign i S := by simp [sign]

@[simp] theorem sign_sq (i : ι) (S : Finset ι) : sign i S ^ 2 = 1 := by
  simp [sign,←Complex.ofReal_pow]

@[simp] theorem sign_mul_self (i : ι) (S : Finset ι) : sign i S * sign i S=1 := by rw [←sq, sign_sq]

@[simp] theorem sign_insert_self (i : ι) (S : Finset ι) : sign i (insert i S)=sign i S := by simp [sign]

@[simp] theorem sign_erase_self (i : ι) (S : Finset ι) : sign i (S.erase i)=sign i S := by simp [sign]

theorem sign_toggle_comm {i j : ι} {S : Finset ι} (hij : i ≠ j) :
    sign i S * sign j (toggle i S) = -(sign j S * sign i (toggle j S)) := by
  simpa [sign] using congrArg Complex.ofReal (parity_toggle_comm_sign (S := S) hij)

theorem sign_erase_insert {i j : ι} {S : Finset ι} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∉ S) :
    sign i S * sign j (S.erase i) = -(sign j S * sign i (insert j S)) := by
  simpa only [toggle,if_pos hi,if_neg hj] using sign_toggle_comm (S := S) hij

theorem sign_insert_insert {i j : ι} {S : Finset ι} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    sign i S * sign j (insert i S) = -(sign j S * sign i (insert j S)) := by
  simpa only [toggle,if_neg hi,if_neg hj] using sign_toggle_comm (S := S) hij

end UV.ThermalPair.Occupation
