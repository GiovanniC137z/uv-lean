import UV.RelativisticFlightTowerFermi
import UV.RelativisticFlightTowerBudget

/-! An annihilator in the dressed basis is a norm-convergent sum of elementary creators and annihilators in just one momentum block. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Hop
variable (D:Hop) (M:Model) (x:S)
open Sea UV.ThermalPair.Smeared ContinuousLinearMap UV.ThermalPair.Occupation
local notation "sg" => UV.ThermalPair.Occupation.sign

def entry (j:D.Mode M) (i:Label):ℂ:=
  ⟪D.onsite i,D.densityBasis M j.1 j.2⟫

def weight (j:D.Mode M) (i:Label):ℂ:=
  if D.occupied M j then D.entry M j i else conj (D.entry M j i)

def elementary (k:Site) (d:Bool) (i:Label):Op:=
  if hole i=d then lower (k,i) else star (lower (k,i))

theorem singly (k:Site) (d:Bool) (i:Label):
    elementary k d i=swapOp (!d) (electron (k,i)):=by
  cases i <;> cases d <;> simp [elementary,hole,swapOp,electron]

def factorOp (j:D.Mode M) (i:Label):Op:=
  D.weight M j i • elementary j.1 (D.occupied M j) i

theorem operator_sum (j:D.Mode M):HasSum (D.factorOp M j) (D.destroy M j):=by
  have h:HasSum (fun i=>D.entry M j i • electron (j.1,i)) (D.rotateOp M j):=
    Sea.forward D.onsite (D.densityBasis M) electron_car j.1 j.2
  unfold factorOp
  cases e:D.occupied M j
  · simpa [weight,e,singly,destroy,swapOp,star_smul] using h.star
  simpa [weight,e,singly,destroy,swapOp] using h

theorem act_sum (j:D.Mode M) (v:Field):
    HasSum (fun i=>D.weight M j i • elementary j.1 (D.occupied M j) i v) (D.destroy M j v):=
  (D.operator_sum M j).mapL (apply ℂ Field v)

end Hop
end Tower
end Model
end UV.OpticalMoment
