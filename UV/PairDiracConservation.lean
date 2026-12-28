import UV.PairDiracComplete

/-! Grounded incidence routing imposes the original transfers,
including a prescribed column increment for each open chain. The
last balance equation follows from total momentum conservation. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E X : Type} [Fintype E] [DecidableEq E] [Fintype X] {n : ℕ}
    (src dst : E → Option (Fin n)) (ext : X → Option (Fin n))
    (R : WilsonIncidenceBasis (groundedNetworkIncidence src dst).row)
    (a b : E → Direction) (x : Data X)

def attachLeg : Leg E X → Option (Fin n) :=
  Sum.elim ext (fun j => if j.2 then src j.1 else dst j.1)

def imbalance (y : Option (Fin n)) := ∑ i,if ext i=y then transfers x i else 0
def loads (J : Option (Fin n) → Momentum) (v : Fin n) := J (some v)-imbalance ext x (some v)
def incoming (q : E → Momentum) (v : Option (Fin n)) :=
  ∑ i∈labels (attachLeg src dst ext) v,transfers (sockets a b x q) i

omit [DecidableEq E] in
theorem at_node (q : E → Momentum) (v : Fin n) :
    incoming src dst ext a b x q (some v) =
      imbalance ext x (some v)+∑ e,groundedNetworkIncidence src dst e v • q e := by
  rw [incoming,labels,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [attachLeg,Sum.elim_inl,Sum.elim_inr,socket_external,socket_internal,
    Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,orient]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : src j=some v <;> by_cases k : dst j=some v <;>
    simp [groundedNetworkIncidence,h,k]

omit [DecidableEq E] in
theorem node_total (q : E → Momentum) :
    (∑ v,incoming src dst ext a b x q v)=∑ i,transfers x i := by
  unfold incoming labels
  rw [Finset.sum_fiberwise,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [socket_external,socket_internal,Fintype.sum_bool,orient,
    Bool.false_eq_true,if_false,if_true,neg_add_cancel,Finset.sum_const_zero,add_zero]

theorem node_flow (β : Fin n → Momentum) (z : Chords R) (v : Fin n) :
    (∑ e,groundedNetworkIncidence src dst e v • R.flow β z e)=β v := by
  ext k
  have he := congrFun (R.balance β z k) v
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row_apply] at he
  change (EuclideanSpace.proj (𝕜:=ℝ) k) (∑ e,groundedNetworkIncidence src dst e v • R.flow β z e)=_
  rw [map_sum]
  apply Eq.trans _ he
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem all_balances (J : Option (Fin n) → Momentum)
    (hJ : ∑ v,J v=∑ i,transfers x i) (z : Chords R) (v : Option (Fin n)) :
    incoming src dst ext a b x (R.flow (loads ext x J) z) v=J v := by
  have e (v : Fin n) : incoming src dst ext a b x
      (R.flow (loads ext x J) z) (some v)=J (some v) := by
    rw [at_node,node_flow,loads]
    abel
  cases v
  · have ht := (node_total src dst ext a b x (R.flow (loads ext x J) z)).trans hJ.symm
    rw [Fintype.sum_option,Fintype.sum_option] at ht
    simp_rw [e] at ht
    exact add_right_cancel ht
  · exact e _

end UV.PairPlane.Diagonal
