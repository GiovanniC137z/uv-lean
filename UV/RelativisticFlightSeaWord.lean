import UV.RelativisticFlightSeaSlots
import UV.RelativisticFlightSeaSeries

/-! Every internal break is a Parseval pair. A gap may be empty of heat slots. All marks assigned to one slot may occur at a single contact. -/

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

inductive FlightWord (w:Waves X (M.film d)) (μ:Measure X) [SFinite μ] (n:ℕ):
    M.Ticket n→{Y:Type}→ [MeasurableSpace Y]→(ν:Measure Y)→ [SFinite ν]→
      (M.Shot n→M.scene d)→(M.Shot n→M.film d→M.film d→Y→ℂ)→Prop
| gap:FlightWord w μ n .unit μ (fun _=>1)
    (fun _ x y j=>⟪x,w.ψ j⟫*⟪w.ψ j,y⟫)
| next {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P F G Q U}
    (q:M.ChargedSlot D n Q U) (r:FlightWord w μ n P ν G F):
    FlightWord w μ n (Q.join P) (μ.prod ν) (fun u=>U u*G u)
      (fun u x y z=>⟪x,w.ψ z.1⟫*F u ((U u).adjoint (w.ψ z.1)) y z.2)

theorem splice_flight (a:M.FlightWord D w μ n P ν G F):M.Splice d w μ P ν G F:=by
  induction a with
  | gap=>exact M.splice_unit w μ n
  | next q _ ih=>exact M.splice_next (M.charged_slot D q) ih

end Model

end UV.OpticalMoment
