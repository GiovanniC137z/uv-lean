import UV.PhotonLimitAerial
import UV.PhotonLimitSplitPanel

/-! Point insertions, including at the cut itself, furnish admissible half-space observations. Their finite approximations use exactly the same panel as the action. -/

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

open scoped Classical
variable (k:Mode) (l:Ray) (s:ℝ)

def broadcast (b:Bool) (c:ℝ):Deck:=fun i j=>
  if i=k ∧ j=ray l then atom (freq_pos S.pos i) c j.2 b s else 0

theorem sent (b:Bool) (c:ℝ) (p:0≤s):
    Fits S.pos c (S.broadcast k l s b c) (S.tap k l (loc c b s)) where
  mem i j:=by
    dsimp only [broadcast]
    split
    · exact atom_mem _ _ _ _ p
    exact (room _ _ _).zero_mem
  old i:=by
    rw [tap,place_apply,aerial,coord,broadcast]
    split
    · rename_i h
      rw [h.1,h.2]
      rfl
    simp [root]

theorem pickup (n:ℕ) (z x y:Sample) (b:Bool) (c:ℝ):
    let w:=if b then y else x
    emit n (S.broadcast k l s b c) (z,x,y)=
      emit n (S.broadcast k l s false 0) (z,w,w):=by
  intro w
  rw [screen,screen]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  dsimp only [broadcast]
  split
  · rw [hear_atom,hear_atom]
    simp only [Bool.false_eq_true,if_false,w]
  simp only [map_zero]

def detector (p:0≤s):Face S where
  input b c:=S.tap k l (loc c b s)
  hear n z x:=emit n (S.broadcast k l s false 0) (z,x,x)
  side b c:=⟨_,S.sent k l s b c p,fun n z x y=>S.pickup k l s n z x y b c⟩

theorem tap_local:S.Local (fun t=>S.tap k l (t+s)):=by
  refine ⟨|s|,?_⟩
  intro t p
  have a:=abs_le.mp p
  refine ⟨S.detector k l (t-s) (by linarith),
    (S.detector k l (t+s) (by linarith)).times (-1),?_,?_⟩
  · intro c
    simp only [detector,loc,Bool.false_eq_true,if_false]
    ring_nf
  intro c
  simp only [Face.times,detector,loc,if_true,neg_one_smul]
  ring_nf

end Cell
end UV.PhotonLimit
