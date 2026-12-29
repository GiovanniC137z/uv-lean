import UV.RelativisticFlightCoulombSum
import UV.RelativisticFlightKinetic
import UV.RelativisticFlightExhaustion
import UV.RelativisticFlightGraph
import UV.PairDiracRepairCoefficient

/-! The kinetic Wilson line has both vertical pieces at the original optical depth. The finite-order algebra allows the actual signed graph sums, products of separately averaged terms, and vacuum subtractions. -/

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

open UV.FixedShell

theorem raised_transport (χ:ℝ→S→ℝ) (a q:ℝ) (x z:S):
    let b:=a+‖z‖
    cis (q*(χ b x-χ a x))*cis (q*(χ b (x+z)-χ b x))*cis (q*(χ a (x+z)-χ b (x+z)))=
      cis (q*(χ a (x+z)-χ a x)):=by
  dsimp
  rw [←cis_add,←cis_add]
  congr 1
  ring

inductive FlightCoefficient : Coeff→Prop
| graph {n:ℕ} {X:Type} [MeasurableSpace X] {μ:Measure X} [SFinite μ] {P F}
    (e:M.FlightGraph n P μ F) (d:Preparation)
    (a c:Fin n→Packet) (l r:List (Fin n)) (i:exactList (P.left++l)) (j:exactList (P.right++r)):
    FlightCoefficient [M.flightNumerator (M.emptyWeight n) d μ (M.testedValue a c l r F)]
| zero:FlightCoefficient []
| scalar (c:ℂ):FlightCoefficient [Term.constant c]
| add {u v:Coeff} (a:FlightCoefficient u) (b:FlightCoefficient v):FlightCoefficient (u++v)
| scale (c:ℂ) {u:Coeff} (a:FlightCoefficient u):FlightCoefficient (Coeff.scale c u)
| mul {u v:Coeff} (a:FlightCoefficient u) (b:FlightCoefficient v):FlightCoefficient (Coeff.times u v)

theorem moving_depth_flights {u:Coeff} (h:M.FlightCoefficient u):
    Coeff.Good u ∧ ‖Coeff.sum u‖≤Coeff.weight u:=by
  refine ⟨?_,Coeff.abs_sum _⟩
  induction h with
  | graph e d a c l r i j=>exact Coeff.singleton (M.carrier_flight_uv e d a c l r i j).1
  | zero=>simp [Coeff.Good]
  | scalar c=>exact Coeff.singleton (Term.good_const c)
  | add _ _ a b=>exact Coeff.append a b
  | scale c _ a=>exact Coeff.good_scale c a
  | mul _ _ a b=>exact Coeff.good_times a b

end Model

end UV.OpticalMoment
