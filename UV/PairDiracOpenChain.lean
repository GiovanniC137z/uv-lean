import UV.PairDiracRegular

/-! There is no independent charged circulation on an open chain.
For any positive number of insertions the first two Dirac
resolvents provide the spectral integral uniformly in all transfers. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι] {u : ι → Momentum} (hu : ∀ i,‖u i‖≤1)
    (q : ι → Momentum) (z : Line)
def opened (z : Line) (u q : ι → Momentum) (S : Finset ι) (k : Momentum) :=
  jet z u q ∅ [false] S k

theorem open_nil (k : Momentum) :
    opened z u q ∅ k=kernel z k := by
  rw [opened,jet_cons]
  simp [jet.eq_1,chooseLine]

theorem open_step {S : Finset ι} (hs : S≠∅) (k : Momentum) :
    opened z u q S k=kernel z k * ∑ i∈S,diracSlash (u i)*opened z u q (S.erase i) (k+q i) := by
  rw [opened,jet_cons]
  simp only [jet.eq_1,if_neg hs,zero_add,walk,Finset.notMem_empty,if_false,opened]
  rfl

def chainCost (n : ℕ) := (2:ℝ)^n*n.factorial
theorem chain_cost_pos (n : ℕ) : 0≤chainCost n := by unfold chainCost;positivity

theorem chain_succ (n : ℕ) :
    2*((n+1:ℝ)*chainCost n)=chainCost (n+1) := by
  rw [chainCost,chainCost,pow_succ,Nat.factorial_succ]
  push_cast
  ring

include hu
theorem open_one (S : Finset ι) (k : Momentum) :
    ‖opened z u q S k‖≤‖kernel z k‖*chainCost S.card := by
  revert k
  refine Finset.strongInductionOn S ?_
  intro S ih k
  by_cases hs : S=∅
  · simp [hs,open_nil,chainCost]
  rw [open_step q z hs]
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i∈S, 2*chainCost (S.card-1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      apply (norm_mul_le _ _).trans
      rw [slash_norm]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans
      apply (ih _ (Finset.erase_ssubset hi) _).trans
      rw [Finset.card_erase_of_mem hi]
      exact mul_le_mul_of_nonneg_right (kernel_two _ _) (chain_cost_pos _)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
      have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [he,Nat.succ_sub_one,Nat.cast_succ,chain_succ]

theorem open_two {S : Finset ι} (hs : S≠∅) (k : Momentum) :
    ‖opened z u q S k‖≤∑ i∈S,
      (envelope z.1 k*envelope z.1 (k+q i))*chainCost (S.card-1) := by
  rw [open_step q z hs]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (kernel_bound _ _) (norm_sum_le _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (kernel_bound _ _))).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (kernel_bound _ _))
  apply (norm_mul_le _ _).trans
  rw [slash_norm]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans
  apply (open_one hu q z _ _).trans
  rw [Finset.card_erase_of_mem hi]
  exact mul_le_mul_of_nonneg_right (kernel_bound _ _) (chain_cost_pos _)

end UV.PairPlane.Diagonal
