import UV.OpticalEndpointFormProjection

/-! Occupation predicates commute with the free forms. Net charge sums the signed unit charges, while the pair sector requires exactly two occupied modes and charge zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band


variable {n:ℕ}
theorem projected_inner {I:Type} [DecidableEq I] (d:Chart) (P:I→Prop):
    Preserves (keep P) (fun x y=>⟪joint d I x,joint d I y⟫):=by
  apply slots P (Pairing.pull _)
  intro i x y z
  rw [slot_inner,z,map_zero,inner_zero_right]

theorem projected_flat {I:Type} [DecidableEq I] (d:Chart) (j:ℤ) (E:I→ℝ)
    (u:∀ i,0≤E i) (P:I→Prop):Preserves (keep P) (flat d j E):=by
  apply slots P (flat_pair d j E u)
  intro i x y z
  rw [flat_entry,z,(positive_tests (bare_p d j).toPairing x).2,map_zero,inner_zero_right,mul_zero,add_zero]

def net (S:Finset (Signed n)):=∑ i∈S,signedUnit i
def neutral (S:Finset (Signed n)):=net S=0
def doublet (S:Finset (Signed n)):=neutral S ∧ S.card=2
abbrev sector (P:Finset (Signed n)→Prop) (k:fibres n):=P k.1
def Within (P:Finset (Signed n)→Prop):Prop:=∀ i k:Signed n,i.species=k.species→
  ∀ S:Finset (Signed n), k∈S→i∉S.erase k→(P (insert i (S.erase k))↔P S)

theorem swapped (i k:Signed n) (a:i.species=k.species) (S:Finset (Signed n))
    (u:k∈S) (v:i∉S.erase k):
    net (insert i (S.erase k))=net S ∧ (insert i (S.erase k)).card=S.card:=by
  constructor
  · rw [net,Finset.sum_insert v,show signedUnit i=signedUnit k by simp only [signedUnit,a],
      Finset.add_sum_erase _ _ u];rfl
  rw [Finset.card_insert_of_notMem v,Finset.card_erase_of_mem u]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨k,u⟩)

theorem within_net:Within (neutral (n:=n)):=by
  intro i k a S u v
  rw [neutral,neutral,(swapped i k a S u v).1]
theorem within_pair:Within (doublet (n:=n)):=by
  intro i k a S u v
  rw [doublet,doublet,within_net _ _ a S u v,(swapped i k a S u v).2]

theorem add_pair (i k:Mode n) (S:Finset (Signed n))
    (u:species true k∉S) (v:species false i∉insert (species true k) S):
    net (insert (species false i) (insert (species true k) S))=net S ∧
     (insert (species false i) (insert (species true k) S)).card=S.card+2:=by
  rw [net,net,Finset.sum_insert v,Finset.sum_insert u,(signs i).1,(signs k).2,
    Finset.card_insert_of_notMem v,Finset.card_insert_of_notMem u]
  exact ⟨by ring,rfl⟩

end Lowest

end UV.WilsonForm
