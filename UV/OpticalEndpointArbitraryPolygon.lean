import UV.OpticalEndpointArbitraryReversal
import UV.OpticalEndpointArbitraryStep
import UV.OpticalEndpointOrderedPolygon

/-! Reversal in the space and time indices separately yields real traces at every even length, including arbitrary spin entries. -/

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


open SlabKernel AllStrength
variable {X:Type} [MeasurableSpace X] (K:Background X) (μ:Measure X) [IsFiniteMeasure μ]

open SlabOrder
variable {n:ℕ}

def fullWord (n:ℕ) (v:Idx n→(ℝ × X)) :=
  ∏ i,(M.fullEdge K.toEntry (decide (i.val%2=0))).val (v i) (v (i+1))
def fullTime (v:Idx n→(ℝ × X)) (i:Idx n) :=
  M.directSlot (decide (i.val%2=0)) (v i).1 (v (i+1)).1
def fullSpace (v:Idx n→(ℝ × X)) (i:Idx n) :=
  K.hop (v (i+1)).1 (v i).2 (v (i+1)).2

theorem full_reverse (v:Idx n→(ℝ × X)) :
    M.fullWord K n (reflectPath n v)=conj (M.fullWord K n v) := by
  let r:=reflectPath n v
  have a (i:Idx n) : M.fullTime r i= -conj (M.fullTime v i.rev) := by
    change M.directSlot (decide (i.val%2=0)) (v (i.rev+1)).1 (v ((i+1).rev+1)).1=_
    rw [rev_next,rev_slot i]
    exact M.reverse_slot ..
  have b (i:Idx n) : fullSpace K r i=conj (fullSpace K v (i+1).rev) := by
    change K.hop (v ((i+1).rev+1)).1 (v i.rev).2 (v (i+1).rev).2=_
    simp only [fullSpace,rev_next]
    exact K.adj ..
  have ht : (∏ i:Idx n,conj (M.fullTime v i.rev))=∏ i,conj (M.fullTime v i) :=
    Equiv.prod_comp Fin.revPerm (fun i:Idx n=>conj (M.fullTime v i))
  have hw : (∏ i:Idx n,conj (fullSpace K v (i+1).rev))=∏ i,conj (fullSpace K v i) :=
    Equiv.prod_comp ((Equiv.addRight (1:Idx n)).trans Fin.revPerm) (fun i=>conj (fullSpace K v i))
  change (∏ i,M.fullTime r i*fullSpace K r i)=conj (∏ i,M.fullTime v i*fullSpace K v i)
  simp_rw [a,b,Finset.prod_mul_distrib,map_mul,map_prod]
  rw [Finset.prod_neg,ht,hw]
  simp [Idx,pow_add,pow_mul]

abbrev fullPolygonLaw (n:ℕ) := Measure.pi (fun _:Idx n=>M.spaceTime μ)
def fullCycle (n:ℕ) := ∫ v,M.fullWord K n v ∂M.fullPolygonLaw μ n

theorem full_real (n:ℕ) : M.fullCycle K μ n=conj (M.fullCycle K μ n) := by
  rw [fullCycle,←integral_conj,
    ←(reflect_measure n M.slab μ).integral_comp' (M.fullWord K n)]
  exact integral_congr_ae (ae_of_all _ (M.full_reverse K))

theorem full_position (n:ℕ) :
    let L:=M.fullEdge K.toEntry
    (∫ x,∫ y,(oddChain (M.spaceTime μ) (L false) (L true) n).val x y*(L true).val y x
      ∂M.spaceTime μ ∂M.spaceTime μ)=M.fullCycle K μ n := by
  intro L
  rw [closed_cycle_vertex_integral,fullCycle]
  apply integral_congr_ae
  refine ae_of_all _ fun v=>Finset.prod_congr rfl fun i _=>?_
  simp only [cycleSlot,finRotate_succ_apply]
  split <;> simp_all only [decide_true,decide_false] <;> rfl

end Model

end UV.OpticalMoment
