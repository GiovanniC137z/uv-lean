import UV.PhotonLimitCell

/-! Half-space sources are coupled for every cut position. The shared trace is sampled once and each side has its own innovation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable (S:Cell)

structure Face (S:Cell) where
  input:Bool→ℝ→Input
  hear:ℕ→Sample→Sample→ℝ
  side:∀ b:Bool,∀ c:ℝ,∃ v:Deck,Fits S.pos c v (input b c) ∧
    ∀ n z x y,emit n v (z,x,y)=hear n z (if b then y else x)

namespace Face
variable {S:Cell} (A B:Face S)

def blank (S:Cell):Face S where
  input _ _:=0
  hear _ _ _:=0
  side b c:=by
    have h:Fits S.pos c 0 0:=by
      constructor
      · exact fun k j=>(room (freq_pos S.pos k) c j.2).zero_mem
      intro i
      change (0:ℝ)=_
      simp [coord,root]
    refine ⟨0,h,fun n z x y=>?_⟩
    simp [emit,SlabPhoton.cylinder,coord,hub,lhs,rhs]

def add:Face S where
  input b c:=A.input b c+B.input b c
  hear n z x:=A.hear n z x+B.hear n z x
  side b c:=by
    obtain ⟨v,h,l⟩:=A.side b c
    obtain ⟨w,e,r⟩:=B.side b c
    refine ⟨_,h.add e,fun n z x y=>?_⟩
    rw [emit_add,l,r]

def times (r:ℝ):Face S where
  input b c:=r • A.input b c
  hear n z x:=r*A.hear n z x
  side b c:=by
    obtain ⟨v,h,l⟩:=A.side b c
    refine ⟨_,h.smul r,fun n z x y=>?_⟩
    rw [emit_smul,l]

def diff (c:ℝ):Input:=A.input false c-B.input true c

theorem split (c:ℝ):∃ v:Deck,Fits S.pos c v (A.diff B c) ∧
    ∀ n z x y,emit n v (z,x,y)=A.hear n z x-B.hear n z y:=by
  obtain ⟨v,h,l⟩:=A.side false c
  obtain ⟨w,e,r⟩:=B.side true c
  rw [diff,sub_eq_add_neg,←neg_one_smul ℝ (B.input true c)]
  refine ⟨_,h.add (e.smul _),fun n z x y=>?_⟩
  rw [emit_add,emit_smul,l,r]
  simp [sub_eq_add_neg]

end Face
end Cell
end UV.PhotonLimit
