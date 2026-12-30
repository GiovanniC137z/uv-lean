import UV.CoherentFlow

/-! Rebasing one impulse on the next kick gives an exact triangular elimination of the chronological covariance in all dimensions. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



def covariance (w : ℝ) (t : Fin h → ℝ) (i j : Fin h) := drift w |t i-t j|
def Q (w : ℝ) (t : Fin h → ℝ) (k : Fin h → Space n) :=
  ∑ i, ∑ j, covariance w t i j * ⟪k i,k j⟫
def tail {α : Type} (x : Fin (h+1) → α) := fun i : Fin h => x i.succ
def gap (t : Fin (h+2) → ℝ) := t 1-t 0
def shift (w : ℝ) (t : Fin (h+2) → ℝ) (x : Space n) : Fin (h+1) → Space n :=
  Pi.single 0 (drift w (gap t) • x)
def merge (w : ℝ) (t : Fin (h+2) → ℝ) (k : Fin (h+2) → Space n) :=
  tail k + shift w t (k 0)

theorem tail_inc {t : Fin (h+1) → ℝ} (ht : StrictMono t) : StrictMono (tail t) :=
  fun _ _ h => ht (Fin.succ_lt_succ_iff.mpr h)
theorem gap_pos {t : Fin (h+2) → ℝ} (ht : StrictMono t) : 0<gap t :=
  sub_pos.mpr (ht (show (0:Fin (h+2))<1 by exact Fin.zero_lt_one))
theorem q_single (w : ℝ) (t : Fin 1 → ℝ) (k : Fin 1 → Space n) :
    Q w t k=‖k 0‖^2 := by
  simp [Q,covariance,drift0,real_inner_self_eq_norm_sq]
theorem symm (w : ℝ) (t : Fin h → ℝ) (i j : Fin h) :
    covariance w t i j=covariance w t j i := by rw [covariance,covariance,abs_sub_comm]

theorem q_split (w : ℝ) (t : Fin (h+1) → ℝ) (k : Fin (h+1) → Space n) :
    Q w t k=‖k 0‖^2 +
      2*(∑ j : Fin h,covariance w t 0 j.succ * ⟪k 0,k j.succ⟫)+Q w (tail t) (tail k) := by
  rw [Q,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n:=h) (f:=fun j => covariance w t _ j * ⟪k _,k j⟫)]
  rw [Finset.sum_add_distrib]
  have he (i : Fin h) : covariance w t i.succ 0 * ⟪k i.succ,k 0⟫ =
      covariance w t 0 i.succ * ⟪k 0,k i.succ⟫ := by rw [symm,real_inner_comm]
  simp_rw [he]
  rw [show covariance w t 0 0=1 by simp [covariance,drift0],one_mul,real_inner_self_eq_norm_sq]
  unfold Q covariance tail
  ring

theorem q_shift (w : ℝ) (t : Fin (h+1) → ℝ) (k : Fin (h+1) → Space n) (x : Space n) :
    Q w t (k+Pi.single 0 x) = Q w t k + ‖x‖^2 +
      2*∑ j,covariance w t 0 j * ⟪x,k j⟫ := by
  have he : tail (k+Pi.single 0 x)=tail k := by
    ext j
    simp [tail]
  rw [q_split,q_split w t k,he,Fin.sum_univ_succ]
  simp only [Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne (Fin.succ_ne_zero _),
    add_zero,norm_add_sq_real,inner_add_left,mul_add,Finset.sum_add_distrib]
  rw [show covariance w t 0 0=1 by simp [covariance,drift0],real_inner_comm x (k 0)]
  ring

theorem covariance_merge (w : ℝ) {t : Fin (h+2) → ℝ} (ht : StrictMono t)
    (i : Fin (h+1)) : covariance w t 0 i.succ =
      covariance w (tail t) 0 i * drift w (gap t) := by
  have hs : t 1 ≤ t i.succ := ht.monotone (show (1:Fin (h+2))≤ i.succ by
    change (1:ℕ) ≤ i.val+1
    omega)
  unfold covariance tail drift gap
  rw [abs_of_nonpos (sub_nonpos.mpr (ht.monotone (Fin.zero_le _))),
    show (0:Fin (h+1)).succ=1 from rfl,abs_of_nonpos (sub_nonpos.mpr hs),←exp_add]
  congr 1
  ring

theorem q_merge (w : ℝ) {t : Fin (h+2) → ℝ} (ht : StrictMono t)
    (k : Fin (h+2) → Space n) :
    Q w t k=spread w (gap t)*‖k 0‖^2 + Q w (tail t) (merge w t k) := by
  unfold merge shift
  rw [q_shift,q_split w t k,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp_rw [covariance_merge w ht,real_inner_smul_left,←mul_assoc]
  unfold tail spread
  ring

end UV.CoherentVisit
