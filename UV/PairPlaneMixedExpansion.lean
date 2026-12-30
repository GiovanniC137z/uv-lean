import UV.PairPlaneMixedLinear

/-! Simultaneous subtraction in all labels by a finite expansion. This occurs after both insertions of the coupled slash have been differentiated. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def top (P : Modes n) (u : Fin (j+1) → ℝ) : SpinRow :=
  evolution P j u Finset.univ

def diff (P Q : Modes n) (B : Finset (Fin n)) : Modes n :=
  fun i => if i ∈ B then P i - Q i else P i

def patch (P Q : Modes n) (B : Finset (Fin n)) : Modes n :=
  fun i => if i ∈ B then Q i else P i

theorem diff_one (P Q : Modes n) {b : Fin n} {B : Finset (Fin n)} (hb : b ∉ B) :
    Vary b (diff P Q B) (diff (patch P Q {b}) Q B) (diff P Q (insert b B)) := by
  constructor
  · simp [diff,patch,hb]
  · intro i hi
    simp [diff,patch,hi]

theorem patch_insert (P Q : Modes n) (S : Finset (Fin n)) (b : Fin n) :
    patch (patch P Q {b}) Q S = patch P Q (insert b S) := by
  ext1 i
  by_cases h : i = b <;> simp [patch,h]

theorem diff_formula (P Q : Modes n) (u : Fin (j+1) → ℝ) (B : Finset (Fin n)) :
    top (diff P Q B) u =
    ∑ S ∈ B.powerset, (-1 : ℂ)^S.card • top (patch P Q S) u := by
  induction B using Finset.induction_on generalizing P with
  | empty => unfold diff patch; simp
  | @insert b B hb ih =>
    have h : top (diff P Q (insert b B)) u =
        top (diff P Q B) u - top (diff (patch P Q {b}) Q B) u :=
      (varies_evolution (diff_one P Q hb) j u).2 _ (Finset.mem_univ _)
    rw [h,ih,ih,Finset.sum_powerset_insert hb,sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hh : b ∉ S := fun hi => hb (Finset.mem_powerset.mp hS hi)
    rw [Finset.card_insert_of_notMem hh,pow_succ,mul_neg_one,neg_smul,patch_insert]

end UV.PairPlane.Rooted
