import UV.RelativisticFlightTowerSeries
import UV.RelativisticFlightTowerSlots

/-! Word constructors expose every charged time and mass resolution. -/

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

inductive FlightWord (w:Waves X (D.Film M)) (μ:Measure X) [SFinite μ] (n:ℕ):
    Fee n→{Y:Type}→ [MeasurableSpace Y]→(ν:Measure Y)→ [SFinite ν]→
      (Shot n→Op M D)→(Shot n→D.Film M→D.Film M→Y→ℂ)→Prop
| gap:FlightWord w μ n .empty μ (fun _=>1)
    (fun _ x y j=>⟪x,w.ψ j⟫*⟪w.ψ j,y⟫)
| next {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P F G Q U}
    (q:ChargedSlot M D n Q U) (r:FlightWord w μ n P ν G F):
    FlightWord w μ n (Q.join P) (μ.prod ν) (fun u=>U u*G u)
      (fun u x y z=>⟪x,w.ψ z.1⟫*F u ((U u).adjoint (w.ψ z.1)) y z.2)

theorem splice_flight (a:FlightWord M D w μ n P ν G F):Splice M D w μ P ν G F:=by
  induction a with
  | gap=>exact splice_unit M D w μ n
  | next q _ ih=>exact splice_next M D (charged_slot M D q) ih

end Visits
end Tower
end Model
end UV.OpticalMoment
