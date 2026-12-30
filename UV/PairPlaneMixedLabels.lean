import UV.PairPlaneMixedSlot

/-! The two entries of an ordered direct contact remain distinct interpolation variables. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

abbrev Word (j n : ℕ) := Fin j → Block n
abbrev Split (j : ℕ) := Fin j → Bool

def orb : Block n → Bool → ℕ
  | .inl _, false => 1
  | _, _ => 0

def contact : Block n → ℕ
  | .inl _ => 0
  | .inr _ => 1

def pot : Block n → Bool → List (Fin n)
  | .inl i, false => [i]
  | .inl _, true => []
  | .inr (i,l), _ => [i,l]

def curl : Block n → Bool → List (Fin n)
  | .inl i, true => [i]
  | _, _ => []

theorem legs_split (b : Block n) (s : Bool) : legs b = pot b s ++ curl b s := by
  rcases b with i|⟨i,l⟩ <;> cases s <;> rfl

def profile (v : Word j n) (z : Split j) := fun i => orb (v i) (z i)
def pairs (v : Word j n) := ∑ i, contact (v i)

theorem profile_le (v : Word j n) (z : Split j) (i) : profile v z i ≤ 1 := by
  unfold profile
  rcases v i with k|⟨k,l⟩ <;> cases z i <;> simp [orb]

theorem total_count {v : Word j n} (hv : multilinear v) : j + pairs v = n := by
  have h := hv.length_eq
  have hl (b : Block n) : (legs b).length = 1 + contact b := by
    rcases b with i|⟨i,l⟩ <;> rfl
  simp only [List.length_flatMap,List.length_ofFn,List.map_ofFn,Function.comp_def,
    List.sum_ofFn,hl,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] at h
  exact h

abbrev Pot (v : Word j n) (z : Split j) := Σ i, Fin (pot (v i) (z i)).length
abbrev Curl (v : Word j n) (z : Split j) := Σ i, Fin (curl (v i) (z i)).length
abbrev marks (v : Word j n) (z : Split j) := Fintype.card (Pot v z)

def pLabel (v : Word j n) (z : Split j) (i : Pot v z) := (pot (v i.1) (z i.1)).get i.2
def sLabel (v : Word j n) (z : Split j) (i : Curl v z) := (curl (v i.1) (z i.1)).get i.2

theorem mark_count (v : Word j n) (z : Split j) :
    marks v z = (∑ i,profile v z i) + 2 * pairs v := by
  simp only [marks,Pot,Fintype.card_sigma,Fintype.card_fin,pairs,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold profile
  rcases v i with k|⟨k,l⟩ <;> cases z i <;> rfl

end UV.PairPlane.Rooted
