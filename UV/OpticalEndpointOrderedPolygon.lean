import UV.OpticalEndpointOrderedReverse
import UV.OpticalEndpointOrderedBounded

/-! Pointwise conjugation of the alternating polygon for the actual moving widths and original time labels. No time reversal of the radial path is involved. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabOrder SlabKernel
variable {n:ℕ} (p:M.Path) (A:Flux) (e:ℝ)

def orderedWord (n:ℕ) (v:Idx n→TwoBandPoint) :=
  ∏ i,M.edgeValue p A e (decide (i.val%2=0)) (v i) (v (i+1))
def timePart (v:Idx n→TwoBandPoint) (i:Idx n) :=
  M.directSlot (decide (i.val%2=0)) (v i).1 (v (i+1)).1
def spacePart (v:Idx n→TwoBandPoint) (i:Idx n) :=
  M.stepSpace p A e (v (i+1)).1 (v i).2 (v (i+1)).2

theorem ordered_reverse (v:Idx n→TwoBandPoint) :
    M.orderedWord p A e n (revEquiv n v)=conj (M.orderedWord p A e n v) := by
  let r:=revEquiv n v
  have a (i:Idx n) : M.timePart r i= -conj (M.timePart v i.rev) := by
    change M.directSlot (decide (i.val%2=0)) (v (i.rev+1)).1 (v ((i+1).rev+1)).1=_
    rw [rev_next,rev_slot i]
    exact M.reverse_slot ..
  have b (i:Idx n) : M.spacePart p A e r i=conj (M.spacePart p A e v (i+1).rev) := by
    change M.stepSpace p A e (v ((i+1).rev+1)).1 (v i.rev).2 (v (i+1).rev).2=_
    simp only [spacePart,rev_next]
    exact M.step_reverse ..
  have ht : (∏ i:Idx n,conj (M.timePart v i.rev))=∏ i,conj (M.timePart v i) :=
    Equiv.prod_comp Fin.revPerm (fun i:Idx n=>conj (M.timePart v i))
  have hw : (∏ i:Idx n,conj (M.spacePart p A e v (i+1).rev))=∏ i,conj (M.spacePart p A e v i) :=
    Equiv.prod_comp ((Equiv.addRight (1:Idx n)).trans Fin.revPerm) (fun i=>conj (M.spacePart p A e v i))
  change (∏ i,M.timePart r i*M.spacePart p A e r i)=conj (∏ i,M.timePart v i*M.spacePart p A e v i)
  simp_rw [a,b,Finset.prod_mul_distrib,map_mul,map_prod]
  rw [Finset.prod_neg,ht,hw]
  simp [Idx,pow_add,pow_mul]

abbrev polygonLaw (n:ℕ) := Measure.pi (fun _:Idx n=>M.boxLaw)
def orderedCycle (n:ℕ) := ∫ v,M.orderedWord p A e n v ∂M.polygonLaw n

theorem ordered_real (n:ℕ) : M.orderedCycle p A e n=conj (M.orderedCycle p A e n) := by
  rw [orderedCycle,←integral_conj,
    ←(reversal_measure n M.slab M.cellLaw).integral_comp' (M.orderedWord p A e n)]
  exact integral_congr_ae (ae_of_all _ (M.ordered_reverse p A e))

theorem ordered_position (hp:M.inside p) (n:ℕ) :
    let K:=M.slabHop p A e hp
    (∫ x,∫ y,(oddChain M.boxLaw (K false) (K true) n).val x y*(K true).val y x
      ∂M.boxLaw ∂M.boxLaw)=M.orderedCycle p A e n := by
  intro K
  rw [closed_cycle_vertex_integral,orderedCycle]
  apply integral_congr_ae
  refine ae_of_all _ fun v=>Finset.prod_congr rfl fun i _=>?_
  simp only [cycleSlot,finRotate_succ_apply]
  split <;> simp_all only [decide_true,decide_false] <;> rfl

end Model

end UV.OpticalMoment
