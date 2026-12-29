import UV.RelativisticFlightCut
import UV.RelativisticFlightItinerary
import UV.RelativisticFlightOpen
import UV.RelativisticFlightPrepared

/-! Finite charged words and their products at a common normal history and common Wick momenta. A nonempty trace starts at a heat cut, an open word at a packet pair. Ordering, fermionic signs and momentum conservation act on the full sampled histories. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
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
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q:M.Ticket n} {F:M.Trial n→X→ℂ} {G:M.Trial n→Y→ℂ}

inductive FlightGraph (n:ℕ) : M.Ticket n→{X:Type}→ [MeasurableSpace X]→
    (μ:Measure X)→ [SFinite μ]→(M.Trial n→X→ℂ)→Prop
| reference:FlightGraph n .unit (Measure.dirac ()) (fun _ _=>1)
| loop (A:M.HeatHop n) {y:M.Trial n→S} (d:Measurable y):
    FlightGraph n A.traceTicket A.closedLaw (A.anchorValue y)
| openLine (a b:FlightProbe) {y:M.Trial n→Site} (d:Measurable y):
    FlightGraph n (a.probeTicket b) Measure.count (a.pair b y)
| heat {X:Type} [MeasurableSpace X] {μ:Measure X} [SFinite μ] {P F}
    (f:FlightGraph n P μ F) (A:M.HeatHop n) {k:M.Trial n × X→S} (d:Measurable k):
    FlightGraph n (P.join A.timeTicket) (μ.prod A.ordinaryLaw) (A.insertHop F k)
| flight {X:Type} [MeasurableSpace X] {μ:Measure X} [SFinite μ] {P F}
    (f:FlightGraph n P μ F) (D:M.Itinerary n X):
    FlightGraph n (P.join (M.flightTicket 1 D.marks)) (μ.prod (Flight.law M.m M.T)) (D.follow F)
| multiply {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν] {P Q F G}
    (f:FlightGraph n P μ F) (g:FlightGraph n Q ν G):
    FlightGraph n (P.join Q) (μ.prod ν) (fun u z=>F u z.1*G u z.2)
| coefficient {X:Type} [MeasurableSpace X] {μ:Measure X} [SFinite μ] {P F}
    (f:FlightGraph n P μ F) (c:ℂ):
    FlightGraph n ((Ticket.fixed ‖c‖ (norm_nonneg c)).join P) μ (fun u x=>c*F u x)
| mask {X:Type} [MeasurableSpace X] {μ:Measure X} [SFinite μ] {P F}
    (f:FlightGraph n P μ F) {D:M.Trial n × X→ℂ} (d:Measurable D) (r:∀ x,‖D x‖≤1):
    FlightGraph n P μ (M.restrictedFlight D F)

theorem flight_words (e:M.FlightGraph n P μ F):M.FlightPiece P μ F:=by
  induction e with
  | reference=>exact M.unmarked_flight_piece n
  | loop A d=>exact A.anchor_integral d
  | openLine a b d=>exact FlightProbe.pair_piece a b d
  | heat _ A d h=>exact A.add_hop h d
  | flight _ D h=>exact D.price h
  | multiply _ _ a b=>exact M.combine_flight_piece a b
  | coefficient _ c h=>exact M.scalar_flight_piece h c
  | mask _ d r h=>exact M.flight_restrict h d r

theorem carrier_flight_uv (e:M.FlightGraph n P μ F) (d:Preparation)
    (a c:Fin n→Packet) (l r:List (Fin n)) (i:exactList (P.left++l)) (j:exactList (P.right++r)):
    let W:=M.flightNumerator (M.emptyWeight n) d μ (M.testedValue a c l r F)
    W.good ∧ ∃ D:ℝ,0≤D ∧ W.mass≤D*(∑' k,‖d.v k‖^2):=by
  obtain ⟨D,b,h⟩:=M.flight_uniform_terms (n:=n) (M.flightPacket_paid P) 0 d
  have q:=h (M.emptyWeight n) rfl μ (M.flight_joint a c l r (M.flight_words e) i j)
  exact ⟨q.1,D,b,q.2⟩

end Model

end UV.OpticalMoment
