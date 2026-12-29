import UV.RelativisticFlightTowerPositive

/-! Exchanging the two kernels reverses the charged cycle and conjugates its trace. The reversed time edge carries the very same mass index. -/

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
variable {X:Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  (R:Rates M X) (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]
open SlabOrder
variable {n:ℕ}

omit [IsFiniteMeasure μ] [Countable X] [MeasurableSingletonClass X] in
theorem flux_reverse (v:Idx n→(ℝ × X)) :
    R.word K.dagger n (reflectPath n v)=conj (R.word K n v) := by
  let r:=reflectPath n v
  have a (i:Idx n) : R.gate r i= -conj (R.gate v i.rev) := by
    change (R.band (v i.rev).2).directSlot (decide (i.val%2=0)) (v (i.rev+1)).1 (v ((i+1).rev+1)).1=_
    rw [rev_next,rev_slot i]
    exact (R.band (v i.rev).2).reverse_slot ..
  have b (i:Idx n) : fluxSpace K.dagger r i=conj (fluxSpace K v (i+1).rev) := by
    change (fluxPick K.dagger (decide (i.val%2=0))).hop
      (v ((i+1).rev+1)).1 (v i.rev).2 (v (i+1).rev).2=_
    simp only [fluxSpace,rev_next,shifted_even]
    unfold fluxPick
    split <;> rfl
  have ht : (∏ i:Idx n,conj (R.gate v i.rev))=∏ i,conj (R.gate v i) :=
    Equiv.prod_comp Fin.revPerm (fun i:Idx n=>conj (R.gate v i))
  have hw : (∏ i:Idx n,conj (fluxSpace K v (i+1).rev))=∏ i,conj (fluxSpace K v i) :=
    Equiv.prod_comp ((Equiv.addRight (1:Idx n)).trans Fin.revPerm) (fun i=>conj (fluxSpace K v i))
  change (∏ i,R.gate r i*fluxSpace K.dagger r i)=conj (∏ i,R.gate v i*fluxSpace K v i)
  simp_rw [a,b,Finset.prod_mul_distrib,map_mul,map_prod]
  rw [Finset.prod_neg,ht,hw]
  simp [Idx,pow_add,pow_mul]


omit [Countable X] [MeasurableSingletonClass X] in
theorem flux_cycle_flip (n:ℕ) : R.cycle K.dagger μ n=conj (R.cycle K μ n) := by
  rw [cycle,cycle,←integral_conj,
    ←(reflect_measure n M.slab μ).integral_comp' (R.word K.dagger n)]
  exact integral_congr_ae (ae_of_all _ (R.flux_reverse K))

end Rates
end Tower
end Model
end UV.OpticalMoment
