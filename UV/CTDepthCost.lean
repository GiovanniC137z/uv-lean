import UV.CTRootedSource

/-! Power estimates at a single shared positive readout. The constants
are independent of the remaining momentum and interpolation variables. -/
noncomputable section
namespace UV.SectorPlane

abbrev CTDepth := Set.Ioc (0:ℝ) 1
def CTCost (f : CTDepth → ℝ) := ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ r, f r ≤ C*r.val⁻¹^n
def CTBudget {I : Type*} (f : CTDepth → I → ℝ) := ∃ B, CTCost B ∧ ∀ r i, f r i ≤ B r

namespace CTCost
variable {f g : CTDepth → ℝ}

theorem mono (hf : CTCost f) (le : ∀ r, g r ≤ f r) : CTCost g := by
  obtain ⟨C,n,h,b⟩ := hf
  exact ⟨C,n,h,fun r => (le r).trans (b r)⟩

theorem const (c : ℝ) : CTCost (fun _ => c) :=
  ⟨|c|,0,abs_nonneg _,fun _ => by simpa using le_abs_self c⟩

theorem inv : CTCost (fun r => r.val⁻¹) := ⟨1,1,zero_le_one,fun _ => by simp⟩

theorem add (hf : CTCost f) (hg : CTCost g) : CTCost (fun r => f r + g r) := by
  obtain ⟨C,n,h,b⟩ := hf
  obtain ⟨D,m,k,e⟩ := hg
  refine ⟨C+D,max n m,add_nonneg h k,fun r => ?_⟩
  have h1 : 1 ≤ r.val⁻¹ := one_le_inv₀ r.2.1 |>.mpr r.2.2
  rw [add_mul]
  exact add_le_add ((b r).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (le_max_left n m)) h)) ((e r).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (le_max_right n m)) k))

theorem mul (hf : CTCost f) (hg : CTCost g) (hf0 : ∀ r, 0 ≤ f r) (hg0 : ∀ r, 0 ≤ g r) :
    CTCost (fun r => f r*g r) := by
  obtain ⟨C,n,h,b⟩ := hf
  obtain ⟨D,m,k,e⟩ := hg
  refine ⟨C*D,n+m,mul_nonneg h k,fun r => ?_⟩
  apply (mul_le_mul (b r) (e r) (hg0 r) ((hf0 r).trans (b r))).trans_eq
  rw [pow_add]
  ring

theorem pow (hf : CTCost f) (hf0 : ∀ r, 0 ≤ f r) (n : ℕ) : CTCost (fun r => f r^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf (fun r => pow_nonneg (hf0 r) _) hf0

theorem sum {I : Type*} (S : Finset I) {F : I → CTDepth → ℝ} (h : ∀ i, CTCost (F i)) :
    CTCost (fun r => ∑ i ∈ S, F i r) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem prod {I : Type*} (S : Finset I) {F : I → CTDepth → ℝ} (h : ∀ i, CTCost (F i))
    (hn : ∀ i r, 0 ≤ F i r) : CTCost (fun r => ∏ i ∈ S, F i r) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact const _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih (hn i) (fun r => Finset.prod_nonneg fun j _ => hn j r)

end CTCost

namespace CTBudget
variable {I J : Type*} {f g : CTDepth → I → ℝ}

theorem cap (hf : CTBudget f) : ∃ B, CTCost B ∧ (∀ r, 0 ≤ B r) ∧ ∀ r i, f r i ≤ B r := by
  obtain ⟨B,⟨C,n,h,b⟩,e⟩ := hf
  exact ⟨fun r => C*r.val⁻¹^n,⟨C,n,h,fun _ => le_rfl⟩,
    fun r => mul_nonneg h (pow_nonneg (inv_nonneg.mpr r.2.1.le) _),fun r i => (e r i).trans (b r)⟩

theorem mono (hf : CTBudget f) (le : ∀ r i, g r i ≤ f r i) : CTBudget g := by
  obtain ⟨B,h,b⟩ := hf
  exact ⟨B,h,fun r i => (le r i).trans (b r i)⟩

theorem comp (hf : CTBudget f) (φ : CTDepth → J → I) :
    CTBudget (fun r j => f r (φ r j)) := by
  obtain ⟨B,h,b⟩ := hf
  exact ⟨B,h,fun r j => b r (φ r j)⟩

theorem const (C : ℝ) : CTBudget (fun _ (_ : I) => C) :=
  ⟨_,CTCost.const C,fun _ _ => le_rfl⟩

theorem add (hf : CTBudget f) (hg : CTBudget g) :
    CTBudget (fun r i => f r i + g r i) := by
  obtain ⟨B,h,b⟩ := hf
  obtain ⟨D,k,d⟩ := hg
  exact ⟨_,h.add k,fun r i => add_le_add (b r i) (d r i)⟩

theorem mul (hf : CTBudget f) (hg : CTBudget g) (hg0 : ∀ r i, 0 ≤ g r i) :
    CTBudget (fun r i => f r i * g r i) := by
  obtain ⟨B,h,h0,b⟩ := hf.cap
  obtain ⟨D,k,k0,d⟩ := hg.cap
  exact ⟨_,h.mul k h0 k0,fun r i => mul_le_mul (b r i) (d r i) (hg0 r i) (h0 r)⟩

theorem sum (S : Finset J) {F : J → CTDepth → I → ℝ} (h : ∀ j, CTBudget (F j)) :
    CTBudget (fun r i => ∑ j ∈ S, F j r i) := by
  choose B hB b using h
  exact ⟨_,CTCost.sum S hB,fun r i => Finset.sum_le_sum fun j _ => b j r i⟩

end CTBudget
end UV.SectorPlane
