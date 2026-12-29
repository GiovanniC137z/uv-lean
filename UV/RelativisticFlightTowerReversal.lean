import UV.RelativisticFlightTowerMirror

/-! Real traces for a time-independent pair matrix with an arbitrary complex character. Each free rate stays on its own internal leg. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
variable {M:Model}
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Rates
variable {X:Type} [MeasurableSpace X]
  (R:Rates M X) (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

open SlabOrder
variable {n:ℕ}

def held:Prop:=∀ t s x y,K.hop t x y=K.hop s x y
def gate (v:Idx n→(ℝ × X)) (i:Idx n):=
  (R.band (v i).2).directSlot (decide (i.val%2=0)) (v i).1 (v (i+1)).1
def word (n:ℕ) (v:Idx n→(ℝ × X)):=∏ i,R.gate v i*fluxSpace K v i

theorem undo (a:held K) (v:Idx n→(ℝ × X)):
    R.word K n (mirror M n v)=conj (R.word K n v):=by
  let r:=mirror M n v
  have g (i:Idx n):R.gate r i=conj (R.gate v (i.rev+1)):=by
    change (R.band (v (i.rev+1)).2).directSlot (decide (i.val%2=0))
      (M.T-(v (i.rev+1+1)).1) (M.T-(v ((i+1).rev+1+1)).1)=_
    rw [rev_next,same_parity i]
    exact direct_mirror _ _ _ _
  have h (i:Idx n):fluxSpace K r i=conj (fluxSpace K v i.rev):=by
    change (fluxPick K (decide (i.val%2=0))).hop (M.T-(v ((i+1).rev+1+1)).1)
      (v (i.rev+1)).2 (v ((i+1).rev+1)).2=_
    rw [rev_next,rev_slot i,fluxSpace]
    cases e:decide (i.rev.val%2=0) <;> simp only [fluxPick,Entry.dagger,Bool.not_true,Bool.not_false,
      if_true,Bool.false_eq_true,if_false,starRingEnd_self_apply]
    · exact congrArg (starRingEnd ℂ) (a ..)
    · exact a ..
  have w:(∏ i:Idx n,conj (R.gate v (i.rev+1)))=∏ i,conj (R.gate v i):=
    Equiv.prod_comp (spacePerm n) (fun i=>conj (R.gate v i))
  have y:(∏ i:Idx n,conj (fluxSpace K v i.rev))=∏ i,conj (fluxSpace K v i):=
    Equiv.prod_comp Fin.revPerm (fun i=>conj (fluxSpace K v i))
  change (∏ i,R.gate r i*fluxSpace K r i)=conj (∏ i,R.gate v i*fluxSpace K v i)
  simp_rw [g,h,Finset.prod_mul_distrib,map_mul,map_prod]
  rw [w,y]

def cycle (n:ℕ) := ∫ v,R.word K n v ∂M.fullPolygonLaw μ n

theorem cycle_real (a:held K) (n:ℕ):R.cycle K μ n=conj (R.cycle K μ n):=by
  rw [cycle,←integral_conj,←(mirror_law M μ n).integral_comp' (R.word K n)]
  exact integral_congr_ae (ae_of_all _ (R.undo K a))

end Rates
end Tower
end Model
end UV.OpticalMoment
