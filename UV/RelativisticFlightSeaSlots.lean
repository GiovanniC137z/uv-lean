import UV.RelativisticFlightSeaDressing
import UV.RelativisticFlightSeaRibbon
import UV.RelativisticFlightSeaColumn

/-! Generated slots use only the marked heat-flight kernels and the two unmarked off-diagonal kernels. An arbitrary number of exact inverse blocks may be retained, with all reciprocal translates. -/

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
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
open UV.FixedShell
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q R:M.Ticket n}
variable {w:Waves X (M.film d)}
    {U G L:M.Shot n→M.scene d} {F:M.Shot n→M.film d→M.film d→Y→ℂ}
variable (D:PairSpecies d)

inductive RibbonSource (n:ℕ):M.Ribbon n d→Prop
| vacant (i:Bool):RibbonSource n (M.unmarkedSide D n i)
| marked (A:M.HeatFlight n d):RibbonSource n A.ribbon

inductive ChargedSlot (n:ℕ):M.Ticket n→(M.Shot n→M.scene d)→Prop
| basic {A:M.Ribbon n d} (r:M.RibbonSource D n A):ChargedSlot n A.totalFee A.raw
| offset {P U} (g:ChargedSlot n P U) {y:M.Trial n→Site} (a:Measurable y):
    ChargedSlot n P (fun p=>U (M.route y p))
| inverse {P U} (g:ChargedSlot n P U) (i j:Bool) {y:M.Trial n→Site} (a:Measurable y):
    ChargedSlot n ((M.inverseFee D n).join P) (fun p=>M.refill D i j y p*U p)

theorem charged_slot (a:M.ChargedSlot D n P U):M.SceneEdge d P U:=by
  induction a with
  | basic _=>exact M.ribbon_edge _
  | offset _ a h=>exact M.edge_shift h a
  | inverse _ i j a h=>exact M.refill_slot D i j a h

inductive ChargedTip (n:ℕ):M.Ticket n→(M.Shot n→M.film d)→Prop
| incoming (T:M.Transit n) (a:FlightProbe) {s:M.Trial n→ℝ} (b:Measurable s) (i:Fin d):
    ChargedTip n ((T.columnFee d).join (M.singleProbe a)) (T.picked a s i)
| outgoing {A:M.Ribbon n d} (r:M.RibbonSource D n A) (a:FlightProbe) {s:M.Trial n→SpinTime d}
    {y:M.Trial n→Site} (b:Measurable s) (e:Measurable y):
    ChargedTip n ((M.singleProbe a).join A.rowFee) (M.exitPacket A a s y)
| offset {P x} (g:ChargedTip n P x) {y:M.Trial n→Site} (a:Measurable y):
    ChargedTip n P (fun p=>x (M.route y p))
| inverse {P x} (g:ChargedTip n P x) (i j:Bool) {y:M.Trial n→Site} (a:Measurable y):
    ChargedTip n ((M.inverseFee D n).join P) (fun p=>M.refill D i j y p (x p))

theorem charged_tip {x:M.Shot n→M.film d} (a:M.ChargedTip D n P x):M.SceneTip d P x:=by
  induction a with
  | incoming T a b i=>exact T.picked_paid a b i
  | outgoing _ a b e=>exact M.exit_paid _ a b e
  | offset _ a h=>exact M.tip_shift h a
  | inverse _ i j a h=>exact M.refill_column D i j a h

end Model

end UV.OpticalMoment
