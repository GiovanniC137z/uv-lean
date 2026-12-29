import UV.RelativisticFlightSeaWord
import UV.RelativisticFlightSeaCycle
import UV.RelativisticFlightSeaEnds

/-! An arbitrary distribution of marks, repeated vertices, determinant cycles, disconnected products and endpoint pieces is permitted. Cycles have two cuts even at one contact. Measurable phases and momentum or spin constraints may be imposed after assembly. -/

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

inductive DressedFlight (w:Waves X (M.film d)) (μ:Measure X) [SFinite μ] (n:ℕ):
    M.Ticket n→{Y:Type}→ [MeasurableSpace Y]→(ν:Measure Y)→ [SFinite ν]→
      (M.Trial n→Y→ℂ)→Prop
| free {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P F}
    (a:M.FlightGraph n P ν F):DressedFlight w μ n P ν F
| cycle {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P Q R F G U L}
    (a:M.FlightWord D w μ n P ν G F) (b:M.ChargedSlot D n Q U) (c:M.ChargedSlot D n R L):
    DressedFlight w μ n (P.join (Q.join R)) (Measure.count.prod (μ.prod ν)) (M.circleValue w U L F)
| line {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P Q R F G x y}
    (a:M.FlightWord D w μ n P ν G F) (b:M.ChargedTip D n Q x) (c:M.ChargedTip D n R y):
    DressedFlight w μ n (P.join (Q.join R)) (Measure.count.prod ν) (M.strand x y F)
| product {Y Z:Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {ν:Measure Y} {ρ:Measure Z} [SFinite ν] [SFinite ρ] {P Q F G}
    (e:DressedFlight w μ n P ν F) (a:DressedFlight w μ n Q ρ G):
    DressedFlight w μ n (P.join Q) (ν.prod ρ) (fun u z=>F u z.1*G u z.2)
| weight {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P F}
    (e:DressedFlight w μ n P ν F) (a:ℂ):
    DressedFlight w μ n ((Ticket.fixed ‖a‖ (norm_nonneg a)).join P) ν (fun u z=>a*F u z)
| restrict {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P F}
    (e:DressedFlight w μ n P ν F) {f:M.Trial n × Y→ℂ} (m:Measurable f) (a:∀ z,‖f z‖≤1):
    DressedFlight w μ n P ν (M.restrictedFlight f F)

theorem dressed_flight (t:w.tight μ) {F:M.Trial n→Y→ℂ} (e:M.DressedFlight D w μ n P ν F):
    M.FlightPiece P ν F:=by
  induction e with
  | free a=>exact M.flight_words a
  | cycle a b c=>exact M.scene_cycle t (M.splice_flight D a) (M.charged_slot D b) (M.charged_slot D c)
  | line a b c=>exact M.scene_line t (M.splice_flight D a) (M.charged_tip D b) (M.charged_tip D c)
  | product _ _ f g=>exact M.combine_flight_piece f g
  | weight _ a ih=>exact M.scalar_flight_piece ih a
  | restrict _ m a ih=>exact M.flight_restrict ih m a

end Model

end UV.OpticalMoment
