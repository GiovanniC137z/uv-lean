import UV.ZeroKuboTwist

/-! The magnetic Wilson phase has norm one. Conjugating by a real distance function costs only the small weighted Schur norm of the change. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} (M : Mesh I) {s B : ℝ}
def weight (s : ℝ) (o : I) (i : I) : ℂ := (s*M.d i o : ℝ)
def tiltStep (s : ℝ) (o i j : I) := s*M.d i o-s*M.d j o

theorem weight_gap (hs : 0≤s) (o i j : I) : |tiltStep M s o i j|≤s*M.d i j := by
  unfold tiltStep
  have h₁ := mul_le_mul_of_nonneg_left (M.triangle i j o) hs
  have h₂ := mul_le_mul_of_nonneg_left (M.triangle j i o) hs
  rw [M.symm j i] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem exp_diff {x b : ℝ} (h0 : 0≤b) (hx : |x|≤b) :
    |Real.exp x-1| ≤ b*Real.exp b := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  apply abs_le.mpr
  constructor
  · have h := Real.add_one_le_exp x
    have hi := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr h0) h0
    nlinarith
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) h0,
      mul_le_mul_of_nonneg_right hu (Real.exp_pos x).le]

theorem exp_penny {d s : ℝ} (hd : 0≤d) (hs : 0≤s) (hu : s≤1) :
    s*d*Real.exp (s*d)*Real.exp (-3*d) ≤ s*Real.exp (-1*d) := by
  rw [mul_assoc,←Real.exp_add,show -1*d= -d by ring]
  calc
    _ ≤ s*Real.exp d*Real.exp (s*d+ -3*d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show d≤Real.exp d by linarith [Real.add_one_le_exp d]) hs)
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hs

variable (hs : 0≤s) (hu : s≤1) (hB : 0≤B) {A : Mat I}
    (ha : ∀ i j, ‖A i j‖≤B*shell M 3 i j)
include hs hu hB ha
theorem conjugate_cost (o i j : I) :
    ‖(twist (weight M s o) A-A) i j‖≤(s*B)*shell M 1 i j := by
  have h := exp_diff (mul_nonneg hs (M.d0 i j)) (weight_gap M hs o i j)
  have h1 : ‖Complex.exp (weight M s o i-weight M s o j)-1‖≤s*M.d i j*Real.exp (s*M.d i j) := by
    unfold weight
    rw [←Complex.ofReal_sub,←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact h
  rw [Matrix.sub_apply,twist_apply,←sub_one_mul,norm_mul]
  apply (mul_le_mul h1 (ha i j) (norm_nonneg _) ((norm_nonneg _).trans h1)).trans
  simp only [shell_eq,decay]
  have hh := mul_le_mul_of_nonneg_left (exp_penny (M.d0 i j) hs hu)
    (mul_nonneg hB (mul_nonneg (M.r0 i) (M.r0 j)))
  linarith only [hh]

theorem conjugate_row (o i j : I) :
    ‖twist (weight M s o) A i j‖≤B*shell M 1 i j := by
  rw [twist_norm]
  change Real.exp (tiltStep M s o i j) * ‖A i j‖≤_
  apply (mul_le_mul_of_nonneg_left (ha i j) (Real.exp_pos _).le).trans
  simp only [shell_eq,decay]
  rw [mul_left_comm,mul_left_comm (Real.exp _),←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hB
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (M.r0 i) (M.r0 j))
  exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (weight_gap M hs o i j)).2,M.d0 i j])

end UV.SlabPhoton.FiniteHop
