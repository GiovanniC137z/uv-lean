import UV.OpticalEndpointArbitraryPolygon
import UV.OpticalEndpointBundleInverse

/-! Conjugation of a slab cycle with independent upper and adjoint lower slots. Reflection moves the temporal and spatial indices by distinct permutations. -/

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


open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
variable (K L R:Entry X)

open SlabOrder
variable {n:ℕ}

def fluxPick (i:Bool) := if i then K.dagger else K
def fluxSpace (v:Idx n→(ℝ × X)) (i:Idx n) :=
  (fluxPick K (decide (i.val%2=0))).hop (v (i+1)).1 (v i).2 (v (i+1)).2

def fluxWord (n:ℕ) (v:Idx n→(ℝ × X)) := ∏ i,M.fullTime v i*fluxSpace K v i

theorem shifted_even (i:Idx n) :
    decide ((i+1).rev.val%2=0)=decide (i.val%2=0) := by
  have hi:=i.isLt
  simp only [decide_eq_decide,Fin.val_rev,Fin.val_add,Fin.val_one]
  by_cases h:i.val+1<2*n+2
  · rw [Nat.mod_eq_of_lt h]
    omega
  have e:i.val+1=2*n+2:=by omega
  rw [e,Nat.mod_self]
  omega

theorem flux_reverse (v:Idx n→(ℝ × X)) :
    M.fluxWord K.dagger n (reflectPath n v)=conj (M.fluxWord K n v) := by
  let r:=reflectPath n v
  have a (i:Idx n) : M.fullTime r i= -conj (M.fullTime v i.rev) := by
    change M.directSlot (decide (i.val%2=0)) (v (i.rev+1)).1 (v ((i+1).rev+1)).1=_
    rw [rev_next,rev_slot i]
    exact M.reverse_slot ..
  have b (i:Idx n) : fluxSpace K.dagger r i=conj (fluxSpace K v (i+1).rev) := by
    change (fluxPick K.dagger (decide (i.val%2=0))).hop
      (v ((i+1).rev+1)).1 (v i.rev).2 (v (i+1).rev).2=_
    simp only [fluxSpace,rev_next,shifted_even]
    unfold fluxPick
    split <;> rfl
  have ht : (∏ i:Idx n,conj (M.fullTime v i.rev))=∏ i,conj (M.fullTime v i) :=
    Equiv.prod_comp Fin.revPerm (fun i:Idx n=>conj (M.fullTime v i))
  have hw : (∏ i:Idx n,conj (fluxSpace K v (i+1).rev))=∏ i,conj (fluxSpace K v i) :=
    Equiv.prod_comp ((Equiv.addRight (1:Idx n)).trans Fin.revPerm) (fun i=>conj (fluxSpace K v i))
  change (∏ i,M.fullTime r i*fluxSpace K.dagger r i)=conj (∏ i,M.fullTime v i*fluxSpace K v i)
  simp_rw [a,b,Finset.prod_mul_distrib,map_mul,map_prod]
  rw [Finset.prod_neg,ht,hw]
  simp [Idx,pow_add,pow_mul]

def fluxCycle (n:ℕ) := ∫ v,M.fluxWord K n v ∂M.fullPolygonLaw μ n

theorem flux_cycle_flip (n:ℕ) : M.fluxCycle μ K.dagger n=conj (M.fluxCycle μ K n) := by
  rw [fluxCycle,fluxCycle,←integral_conj,
    ←(reflect_measure n M.slab μ).integral_comp' (M.fluxWord K.dagger n)]
  exact integral_congr_ae (ae_of_all _ (M.flux_reverse K))

theorem flux_position (n:ℕ) :
    let U:=M.fullEdge K false
    let V:=M.fullEdge K.dagger true
    (∫ x,∫ y,(oddChain (M.spaceTime μ) U V n).val x y*V.val y x
      ∂M.spaceTime μ ∂M.spaceTime μ)=M.fluxCycle μ K n := by
  intro U V
  rw [closed_cycle_vertex_integral,fluxCycle]
  apply integral_congr_ae
  refine ae_of_all _ fun v=>Finset.prod_congr rfl fun i _=>?_
  simp only [cycleSlot,finRotate_succ_apply,fullTime,fluxSpace]
  split <;> simp_all only [decide_true,decide_false] <;> rfl

end Model

end UV.OpticalMoment
