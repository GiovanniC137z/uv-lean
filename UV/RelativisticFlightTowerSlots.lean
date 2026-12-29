import UV.RelativisticFlightTowerDressing
import UV.RelativisticFlightTowerIn
import UV.RelativisticFlightTowerExit

/-! Primitive slots use the specified visit, heat symbol and mass law. Momentum translations and every inverse block are explicit constructors. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}
variable (D:Hop)

inductive ChargedSlot (n:ℕ):Fee n→(Shot n→Op M D)→Prop
| basic (A:Ribbon M n):ChargedSlot n (A.totalFee D) (A.raw D)
| offset {P U} (g:ChargedSlot n P U) {y:Modes Photon n→Site} (a:Measurable y):
    ChargedSlot n P (fun p=>U (route y p))
| inverse {P U} (g:ChargedSlot n P U) (i j:Bool) {y:Modes Photon n→Site} (a:Measurable y):
    ChargedSlot n ((fixedFee M D).join P) (fun p=>refill M D i j y p*U p)

theorem charged_slot {P:Fee n} {U:Shot n→Op M D}
    (a:ChargedSlot M D n P U):SceneEdge M D P U:=by
  induction a with
  | basic A=>exact ribbon_edge M D A
  | offset _ a h=>exact edge_shift M D h a
  | inverse _ i j a h=>exact refill_slot M D i j a h

inductive ChargedTip (n:ℕ):Fee n→(Shot n→D.Film M)→Prop
| enter (F:Leg M n) (Q:Packet D) {s:Modes Photon n→ℝ} (b:Measurable s):
    ChargedTip n (incoming F Q b).total (incoming F Q b).slot
| leave (A:Ribbon M n) (Q:Packet D) {s:Modes Photon n→ℝ} (b:Measurable s):
    ChargedTip n (outgoing A Q b).total (outgoing A Q b).slot
| offset {P x} (g:ChargedTip n P x) {y:Modes Photon n→Site} (a:Measurable y):
    ChargedTip n P (fun p=>x (route y p))
| inverse {P x} (g:ChargedTip n P x) (i j:Bool) {y:Modes Photon n→Site} (a:Measurable y):
    ChargedTip n ((fixedFee M D).join P) (fun p=>refill M D i j y p (x p))

theorem charged_tip {P:Fee n} {x:Shot n→D.Film M}
    (a:ChargedTip M D n P x):SceneTip M D P x:=by
  induction a with
  | enter F Q b=>exact (incoming F Q b).tip
  | leave A Q b=>exact (outgoing A Q b).tip
  | offset _ a h=>exact tip_shift M D h a
  | inverse _ i j a h=>exact refill_column M D i j a h

end Visits
end Tower
end Model
end UV.OpticalMoment
