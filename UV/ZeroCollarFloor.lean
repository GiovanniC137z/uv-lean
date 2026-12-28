import UV.ZeroCollarTop
import UV.ZeroCollarWell
import UV.ZeroCollarJensen

/-! Use all the actual radial Dirichlet waves, including arbitrary frequencies on each cell. Only the first cell is dropped from the lower heat sum. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x t : ℝ} {n : ℕ}

def system (n : ℕ) (p : Fin n × ℕ) :=
  localMode (edge n p.1.val) (edge n (p.1.val+1)) p.2

theorem system_orthonormal (hn : 0<n) : Orthonormal ℝ (system n) := by
  classical
  apply orthonormal_iff_ite.mpr
  rintro ⟨i,k⟩ ⟨j,l⟩
  have h := cut_strict zero_lt_one hn
  by_cases h₁ : i=j
  · subst j
    obtain ⟨ha,hab,hb⟩ := cut_bounds zero_lt_one hn i.isLt
    simp only [Prod.mk.injEq,true_and]
    exact local_inner ha hab hb k l
  rw [if_neg (by simp [h₁])]
  apply local_disjoint
  rcases lt_or_gt_of_ne h₁ with hl|hl
  · exact Or.inl (h.monotone (show i.val+1≤j.val from hl))
  · exact Or.inr (h.monotone (show j.val+1 ≤ i.val from hl))

def left_loss (x t : ℝ) (n : ℕ) (p : Fin n × ℕ) :=
  if 0<edge n p.1.val then levels t n (wall x (edge n p.1.val)) p.2 else 0

theorem left_nn (x t : ℝ) (n : ℕ) (p : Fin n × ℕ) : 0≤left_loss x t n p := by
  unfold left_loss
  split
  · exact exp_nonneg _
  exact le_rfl

theorem left_diagonal (B : Tower x) (hx : 0≤x) (ht : 0<t) (hn : 0<n) (p : Fin n × ℕ) :
    left_loss x t n p ≤ B.diagonal t (system n p) := by
  unfold left_loss
  split
  next ha =>
    obtain ⟨_,hab,hb⟩ := cut_bounds zero_lt_one hn p.1.isLt
    apply le_trans _ (jensen_test B hx ht.le (local_test ha hab hb x p.2)
      ((system_orthonormal hn).norm_eq_one p))
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
    apply (local_estimate hx ha hab hb p.2).trans_eq
    rw [waveNumber,price,show cut 0 1 n (p.1.val+1)-edge n p.1.val=(n:ℝ)⁻¹ from edge_step _ _,div_inv_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  exact tsum_nonneg fun i => mul_nonneg (kernel_pos B i).le (sq_nonneg _)

theorem left_sum (B : Tower x) (hx : 0≤x) (ht : 0<t) (hn : 0<n) :
    Summable (left_loss x t n) ∧ (∑' p,left_loss x t n p)≤B.trace t := by
  have h (s : Finset (Fin n × ℕ)) : ∑ p∈s,left_loss x t n p ≤ B.trace t :=
    (Finset.sum_le_sum fun p _ => left_diagonal B hx ht hn p).trans
      (diagonal_sum B ht.le (B.summable hx ht) (system_orthonormal hn) s)
  have hi := summable_of_sum_le (left_nn x t n) h
  exact ⟨hi,le_of_tendsto hi.hasSum (.of_forall h)⟩

theorem trace_lower (B : Tower x) (hx : 0≤x) (ht : 0<t) (hn : 0<n) :
    floorMass x t n≤n+B.trace t := by
  obtain ⟨hi,he⟩ := left_sum B hx ht hn
  apply le_trans _ (add_le_add (le_refl (n:ℝ)) he)
  rw [hi.tsum_prod,tsum_fintype]
  have one : (n:ℝ)=∑ _i : Fin n,(1:ℝ) := by simp
  conv_rhs => lhs;rw [one]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 0<edge n i.val
  · simp only [density,left_loss,if_pos h]
    exact (cell_estimate ht hn _).2.2.trans (add_le_add
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (wall_nn hx _))) le_rfl)
  simp [density,left_loss,h]

end UV.QuarticTrace