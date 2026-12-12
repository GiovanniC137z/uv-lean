import UV.ContinueMomentumRoutingExternal
import UV.MarkedActionFactors
import UV.GeneralRadialGaussian

/-! The Fourier square and the spin numerator for charged winding words.
The transfer variable points from the output momentum to the input momentum,
so that the Fourier profile on each insertion is evaluated at its negative. -/
noncomputable section
open MeasureTheory Real UV.SectorPlane
open scoped Matrix.Norms.L2Operator SchwartzMap ENNReal

namespace UV.ChargedWord

variable {n r : ℕ}
abbrev Wave (n : ℕ) := Fin n → OSFourSpace
abbrev Axes (n : ℕ) := Fin n → UnitVector OSFourSpace
abbrev Block (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

def transfer (q : Wave n) : Block n → OSFourSpace
  | .inl i => q i
  | .inr (i,j) => q i + q j

def symbol (u : Axes n) (q : Wave n) (k : OSFourSpace) : Block n → DiracMatrix
  | .inl i => diracSlash k * diracSlash (u i).val +
      diracSlash (u i).val * diracSlash (k + q i)
  | .inr (i,j) => diracSlash (u i).val * diracSlash (u j).val

def weight (z : Fin n → ℂ) : Block n → ℂ
  | .inl i => z i
  | .inr (i,j) => z i * z j

/-- The Hermitian momentum convention for the minimally coupled slash.
Fourier amplitudes are independent formal marks (real fields can be polarized). -/
def coupled (u : Axes n) (q : Wave n) (z : Fin n → ℂ)
    (f : OSFourSpace → DiracMatrix) (k : OSFourSpace) : DiracMatrix :=
  diracSlash k * f k + ∑ i, z i • (diracSlash (u i).val * f (k + q i))

theorem coupled_square (u : Axes n) (q : Wave n) (z : Fin n → ℂ)
    (f : OSFourSpace → DiracMatrix) (k : OSFourSpace) :
    coupled u q z (coupled u q z f) k =
      ((‖k‖ ^ 2 : ℝ) : ℂ) • f k +
      ∑ b : Block n, weight z b • (symbol u q k b * f (k + transfer q b)) := by
  simp only [coupled, Fintype.sum_sum_type, Fintype.sum_prod_type, weight, symbol, transfer,
    mul_add, Finset.mul_sum, smul_add, Finset.sum_add_distrib, Matrix.mul_smul, Finset.smul_sum, smul_smul,
    ← mul_assoc, diracSlash_sq, Matrix.smul_mul, Matrix.one_mul, add_mul, add_assoc]

def route (q : Wave n) (v : Fin r → Block n) (j : Fin (r+1)) : OSFourSpace :=
  ∑ i : Fin r, if i.val < j.val then transfer q (v i) else 0

theorem route_next (q : Wave n) (v : Fin r → Block n) (j : Fin r) :
    route q v j.succ = route q v j.castSucc + transfer q (v j) := by
  rw [route, route, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i : Fin r => if i.val < j.castSucc.val then
      transfer q (v i) else 0) (Finset.mem_univ j)]
  simp only [Fin.val_succ, Fin.coe_castSucc, lt_add_one, if_true, lt_self_iff_false,
    if_false, zero_add, add_comm (transfer q (v j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
  split_ifs <;> first | rfl | omega

def spin (u : Axes n) (q : Wave n) (v : Fin r → Block n) (k : OSFourSpace) : DiracMatrix :=
  (List.ofFn (fun i => symbol u q (k + route q v i.castSucc) (v i))).prod

def budget (q : Wave n) := ∏ i, (1 + ‖q i‖)

private theorem prod_lower (q : Wave n) (s : Finset (Fin n)) :
    1 ≤ ∏ i ∈ s, (1 + ‖q i‖) := by
  simpa using Finset.prod_le_prod (s := s) (f := fun _ => (1:ℝ))
    (g := fun i => 1 + ‖q i‖) (fun _ _ => zero_le_one)
    (fun i _ => le_add_of_nonneg_right (norm_nonneg _))

theorem budget_ge_one (q : Wave n) : 1 ≤ budget q :=
  prod_lower q Finset.univ

theorem transfer_bound (q : Wave n) (b : Block n) : ‖transfer q b‖ ≤ 2 * budget q := by
  have h (i : Fin n) : ‖q i‖ ≤ budget q :=
    by
      unfold budget
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) (prod_lower q _))
  rcases b with i | ⟨i,j⟩
  · rw [transfer]; linarith [h i, budget_ge_one q]
  · rw [transfer]; exact (norm_add_le _ _).trans (by linarith [h i, h j])

theorem route_bound (q : Wave n) (v : Fin r → Block n) (j : Fin (r+1)) :
    ‖route q v j‖ ≤ r * (2 * budget q) := by
  apply (norm_sum_le _ _).trans
  have hb := budget_ge_one q
  calc
    _ ≤ ∑ _ : Fin r, 2 * budget q := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact transfer_bound q _
      · rw [norm_zero]; linarith
    _ = _ := by simp

set_option maxHeartbeats 600000 in
theorem spin_bound (u : Axes n) (q : Wave n) (v : Fin r → Block n)
    (k : OSFourSpace) (j : Fin (r+1)) :
    ‖(spin u q v k).trace‖ ≤ 4 * (((2+8*r) * budget q) * (1 + ‖k + route q v j‖)) ^ r := by
  have hb := budget_ge_one q
  have hp : 0 < budget q := by linarith
  let C := (2+8*(r:ℝ)) * budget q
  have hc : 2 ≤ C := by dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have h (i : Fin (r+1)) :
      ‖k + route q v i‖ ≤ ‖k + route q v j‖ + r * (4 * budget q) := by
    have hk := norm_sub_le (k + route q v j) (route q v j)
    rw [add_sub_cancel_right] at hk
    linarith [norm_add_le k (route q v i), route_bound q v i, route_bound q v j]
  have hsym (i : Fin r) :
      ‖symbol u q (k + route q v i.castSucc) (v i)‖ ≤ C * (1 + ‖k + route q v j‖) := by
    have h₁ := h i.castSucc
    have h₂ := h i.succ
    rw [route_next, ← add_assoc] at h₂
    cases he : v i with
    | inl a =>
      rw [he, transfer] at h₂
      rw [symbol]
      apply (norm_add_le _ _).trans
      apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
      simp only [wilson_slash_opnorm, (u a).property, mul_one, one_mul]
      have hx := mul_le_mul_of_nonneg_right hc (norm_nonneg (k + route q v j))
      dsimp [C] at *
      linarith
    | inr ab =>
      rcases ab with ⟨a,b⟩
      rw [symbol]
      apply (norm_mul_le _ _).trans
      rw [wilson_slash_opnorm, wilson_slash_opnorm, (u a).property, (u b).property]
      nlinarith [norm_nonneg (k + route q v j)]
  apply (wilson_trace_le_opnorm _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (List.norm_prod_le _).trans
  rw [List.map_ofFn, List.prod_ofFn]
  simpa [C] using Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg _)
    (fun i _ => hsym i)

end UV.ChargedWord
