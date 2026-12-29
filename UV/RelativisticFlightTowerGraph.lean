import UV.RelativisticFlightTowerDirect
import UV.RelativisticFlightTowerWord
import UV.RelativisticFlightTowerLine
import UV.RelativisticFlightTowerCycle

/-! Closed traces and smooth elementary lines, with arbitrary finite products, momentum routings, signs, contractions and bounded multipliers. -/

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
open UV.FixedShell
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q R:Fee n}
variable {w:Waves X (D.Film M)}
    {U G L:Shot n→Op M D} {F:Shot n→D.Film M→D.Film M→Y→ℂ}

inductive DressedFlight (w:Waves X (D.Film M)) (μ:Measure X) [SFinite μ] (n:ℕ):
    Fee n→{Y:Type}→ [MeasurableSpace Y]→(ν:Measure Y)→ [SFinite ν]→
      (Modes Photon n→Y→ℂ)→Prop
| unit:DressedFlight w μ n .empty (Measure.dirac ()) (fun _ _=>1)
| bare (A:Leg M n) (Q R:Packet D) {s t:Modes Photon n→ℝ} {y:Modes Photon n→Site}
    (b:Measurable s) (c:Measurable t) (d:Measurable y):
    DressedFlight w μ n (A.fee.join (Q.fee.join R.fee)) (Measure.count.prod D.C.ν) (direct A Q R s t y)
| cycle {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P Q R F G U L}
    (a:FlightWord M D w μ n P ν G F) (b:ChargedSlot M D n Q U) (c:ChargedSlot M D n R L):
    DressedFlight w μ n (P.join (Q.join R)) (Measure.count.prod (μ.prod ν)) (circleValue M D w U L F)
| line {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P Q R F G x y}
    (a:FlightWord M D w μ n P ν G F) (b:ChargedTip M D n Q x) (c:ChargedTip M D n R y):
    DressedFlight w μ n (P.join (Q.join R)) (Measure.count.prod ν) (strand M D x y F)
| product {Y Z:Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {ν:Measure Y} {ρ:Measure Z} [SFinite ν] [SFinite ρ] {P Q F G}
    (e:DressedFlight w μ n P ν F) (a:DressedFlight w μ n Q ρ G):
    DressedFlight w μ n (P.join Q) (ν.prod ρ) (fun u z=>F u z.1*G u z.2)
| weight {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P F}
    (e:DressedFlight w μ n P ν F) (a:ℂ):
    DressedFlight w μ n ((Fee.scalar ‖a‖ (norm_nonneg a)).join P) ν (fun u z=>a*F u z)
| restrict {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P F}
    (e:DressedFlight w μ n P ν F) {f:Modes Photon n × Y→ℂ} (m:Measurable f) (a:∀ z,‖f z‖≤1):
    DressedFlight w μ n P ν (restrictedFlight f F)

theorem dressed_flight (t:w.tight μ) {F:Modes Photon n→Y→ℂ} (e:DressedFlight M D w μ n P ν F):
    Piece M P ν F:=by
  induction e with
  | unit=>exact unmarked_flight_piece M n
  | bare A Q R b c d=>exact direct_bound A Q R _ _ _ b c d
  | cycle a b c=>exact scene_cycle M D t (splice_flight M D a) (charged_slot M D b) (charged_slot M D c)
  | line a b c=>exact scene_line M D t (splice_flight M D a) (charged_tip M D b) (charged_tip M D c)
  | product _ _ f g=>exact combine_flight_piece M f g
  | weight _ a ih=>exact scalar_flight_piece M ih a
  | restrict _ m a ih=>exact flight_restrict M ih m a

end Visits
end Tower
end Model
end UV.OpticalMoment
