import UV.PairDiracSections
import UV.PairDiracOperator

/-! Uniform bounds for the full packet at each fixed source order,
on every real Hermitian background. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq ι]

def costPacket (V : ι → Mat J) : List Bool → Finset ι → ℝ
  | [],S => if S=∅ then 1 else 0
  | c::cs,S => costPacket V cs S +
      ∑ i∈S.attach,‖V i.val‖*costPacket V (c::cs) (S.erase i.val)
termination_by cs S => cs.length+S.card
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals first | omega | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem i.property) _

omit [Nonempty J] in
theorem packet_cons (V : ι → Mat J) (c : Bool) (cs : List Bool) (S : Finset ι) :
    costPacket V (c::cs) S=costPacket V cs S +
      ∑ i∈S,‖V i‖*costPacket V (c::cs) (S.erase i) := by
  rw [costPacket]
  congr 1
  exact Finset.sum_attach S (fun i => ‖V i‖*costPacket V (c::cs) (S.erase i))

theorem response_bound {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (z : Line) (cs : List Bool) (S : Finset ι) :
    ‖response z B V cs S‖ ≤ costPacket V cs S := by
  induction cs,S using jet_induct with
  | start S => by_cases hs : S=∅ <;> simp [response,costPacket,hs]
  | stepper c cs S ih jf =>
    rw [response_cons,packet_cons]
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (block_bound h _)).trans
    apply (norm_add_le _ _).trans
    refine add_le_add ih ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
    intro i hi
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (jf i hi) (norm_nonneg _))

omit [Nonempty J] in
theorem response_singleton (B : Mat J) (V : ι → Mat J) (z : Line) :
    response z B V [false] ∅ = blockR z B := by
  rw [response_cons]
  simp [response.eq_1,chooseLine]

theorem single_bound {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (z : Line) (S : Finset ι) :
    ‖response z B V [false] S‖ ≤ ‖blockR z B‖*costPacket V [false] S := by
  rw [response_cons,packet_cons]
  apply (norm_mul_le _ _).trans
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (response_bound h V z [] S) ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))))
    (norm_nonneg _)
  intro i _
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (response_bound h V z [false] (S.erase i)) (norm_nonneg _))

theorem open_bound {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (z : Line) (S : Finset ι) (hs : S≠∅) :
    ‖response z B V [false] S‖ ≤
      ((1+‖B‖)*ray z.1)^2*costPacket V [false] S := by
  have he : ‖response z B V [false] S‖ ≤ ‖blockR z B‖^2*costPacket V [false] S := by
    rw [response_cons,packet_cons]
    simp only [response.eq_1,costPacket.eq_1,if_neg hs,zero_add]
    conv_rhs => rw [sq,mul_assoc,Finset.mul_sum]
    apply (norm_mul_le _ _).trans
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
      (norm_nonneg _)
    intro i _
    rw [mul_left_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (single_bound h V z _) (norm_nonneg _))
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (block_tail h z) _)
    ((norm_nonneg _).trans (response_bound h V z _ _)))

end UV.PairPlane.Diagonal
