import UV.PairPlaneMixedMatrix

/-! A constant insertion removes the curl. An unswitched spin label therefore kills the entire matrix product. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def toggle (q : Wave n) (y : Split n) : Wave n := fun i => if y i then q i else 0

def gate (b : Bool) : ℂ := if b then 1 else 0

theorem gate_atom (a : Axes n) (q : Wave n) (y : Split n) (b : Block n) (s : Bool) :
    spinAtom a (toggle q y) b s =
      (∏ k : Fin (curl b s).length, gate (y ((curl b s).get k))) • spinAtom a q b s := by
  rcases b with i|⟨i,l⟩ <;> cases s
  · simp [spinAtom,curl]
  · cases hy : y i <;> simp [spinAtom,curl,toggle,gate,hy,diracSlash]
  · simp [spinAtom,curl]
  · simp [spinAtom,curl]

theorem gate_trace (a : Axes n) (q : Wave n) (v : Word j n) (z : Split j)
    (y : Split n) :
    spinTrace a (toggle q y) v z =
      (∏ i, gate (y (sLabel v z i))) * spinTrace a q v z := by
  unfold spinTrace spinProduct
  simp_rw [gate_atom]
  rw [matrix_smul,map_smul,smul_eq_mul,Fintype.prod_sigma]
  rfl

theorem switch_trace (a : Axes n) (q : Wave n) (v : Word j n) (z : Split j)
    (y : Split n) :
    spinTrace a (toggle q y) v z =
      if (∀ i, y (sLabel v z i) = true) then spinTrace a q v z else 0 := by
  rw [gate_trace]
  split_ifs with h
  · simp [gate,h]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gate,hi]),zero_mul]

end UV.PairPlane.Rooted
