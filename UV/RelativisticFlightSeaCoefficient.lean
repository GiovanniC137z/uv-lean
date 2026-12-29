import UV.RelativisticFlightSeaGraph
import UV.RelativisticFlightSeaDenominator
import UV.PairDiracRepairRecursion
import UV.OpticalEndpointArbitraryConnect

/-! Dressed coefficients with the common determinant integrated once per graph. A test packet may fill any external photon end. Positions and real charged time modes are integrated jointly with the radial and angular preparations. -/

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

variable (p:Preparation)

theorem electric_integral (t:w.tight μ) {H:M.Trial n→Y→ℂ} (a:M.DressedFlight D w μ n P ν H)
    (x y:Fin n→Packet) (l r:List (Fin n)) (i:exactList (P.left++l)) (j:exactList (P.right++r)):
    let W:=M.flightNumerator (M.seaWeight D n) p ν (M.testedValue x y l r H)
    W.good ∧ ∃ C:ℝ,0≤C ∧ W.mass≤C*(∑' k,‖p.v k‖^2):=by
  obtain ⟨C,c,b⟩:=M.flight_uniform_terms (n:=n) (M.flightPacket_paid P) (M.T*M.seaRate D) p
  have q:=b (M.seaWeight D n) rfl ν (M.flight_joint x y l r (M.dressed_flight D t a) i j)
  exact ⟨q.1,C,c,q.2⟩

inductive ElectricOrder (w:Waves X (M.film d)) (μ:Measure X) [SFinite μ]:Coeff→Prop
| graph {n:ℕ} {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P H}
    (a:M.DressedFlight D w μ n P ν H) (x y:Fin n→Packet) (l r:List (Fin n))
    (i:exactList (P.left++l)) (j:exactList (P.right++r)):
    ElectricOrder w μ [M.flightNumerator (M.seaWeight D n) p ν (M.testedValue x y l r H)]
| zero:ElectricOrder w μ []
| add {u v:Coeff} (a:ElectricOrder w μ u) (b:ElectricOrder w μ v):ElectricOrder w μ (u++v)
| scale (c:ℂ) {u:Coeff} (a:ElectricOrder w μ u):ElectricOrder w μ (Coeff.scale c u)

theorem electric_good (t:w.tight μ) {u:Coeff} (a:M.ElectricOrder D p w μ u):
    Coeff.Good u:=by
  induction a with
  | graph q x y l r i j=>exact Coeff.singleton (M.electric_integral D p t q x y l r i j).1
  | zero=>simp [Coeff.Good]
  | add _ _ f g=>exact Coeff.append f g
  | scale c _ f=>exact Coeff.good_scale c f

end Model

end UV.OpticalMoment
