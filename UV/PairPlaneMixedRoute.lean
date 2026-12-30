import UV.PairPlaneMixedOrdering

/-! Each direction translates just the intervals after its own insertion. The product norm costs at most the magnitude of that transfer. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def jump (k : Fin j) (p : Momentum) : Row j :=
  fun l => if k.val < l.val then p else 0

def dir (q : Wave n) (v : Word j n) (z : Split j) (i : Fin (marks v z)) :=
  jump (index v z i).1 (q (proj v z i))

def base (q : Wave n) (v : Word j n) (z : Split j) : Row j :=
  ∑ i : Curl v z, jump i.1 (q (sLabel v z i))

theorem dir_le (q : Wave n) (v : Word j n) (z : Split j) (i : Fin (marks v z)) :
    ‖dir q v z i‖ ≤ ‖q (proj v z i)‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  unfold dir jump
  split_ifs <;> simp

theorem transfer_split (q : Wave n) (b : Block n) (s : Bool) :
    transfer q b = (∑ i : Fin (curl b s).length, q ((curl b s).get i)) +
      ∑ i : Fin (pot b s).length, q ((pot b s).get i) := by
  rcases b with i|⟨i,l⟩ <;> cases s <;>
    simp [transfer,pot,curl,Fin.sum_univ_succ]

theorem route_split (q : Wave n) (v : Word j n) (z : Split j) :
    route q v = base q v z + ∑ i, dir q v z i := by
  have hh : (∑ i, dir q v z i) = ∑ i : Pot v z, jump i.1 (q (pLabel v z i)) :=
    Equiv.sum_comp (index v z) (fun i => jump i.1 (q (pLabel v z i)))
  rw [hh,base,Fintype.sum_sigma,Fintype.sum_sigma,← Finset.sum_add_distrib]
  ext1 l
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [transfer_split q (v k) (z k),Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  by_cases h : k.val < l.val <;> simp [jump,h,sLabel,pLabel]

end UV.PairPlane.Rooted
