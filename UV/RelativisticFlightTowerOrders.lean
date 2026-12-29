import UV.RelativisticFlightTowerIntegrable
import UV.RelativisticFlightTowerGraph
import UV.RelativisticFlightTowerPressure
import UV.RelativisticFlightSeaResult

/-! The common unnormalized multiplier is the actual convergent product, prior to the connected and quotient recursions. -/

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

def core (ν:Measure Y) [SFinite ν] (H:Modes Photon n × Y→ℂ):Term where
  base:=Modes Photon n × Y
  μ:=(tuples photonLaw n).prod ν
  val:=H

def Z:=D.box M M.δ M.bias

theorem determinant:HasProd (fun k=>D.Z M (M.charged k)) (Z M D):=
  D.product M M.spacings _

def numerator (ν:Measure Y) [SFinite ν] (H:Modes Photon n × Y→ℂ):Term:=
  (core ν H).scale (Z M D)

inductive ElectricOrder (w:Waves X (D.Film M)) (μ:Measure X) [SFinite μ]:Coeff→Prop
| graph {n:ℕ} {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P H}
    (a:DressedFlight M D w μ n P ν H) (x y:Fin n→Test) (l r:List (Fin n))
    (i:exactList (P.left++l)) (j:exactList (P.right++r)):
    ElectricOrder w μ [numerator M D ν (tested x y l r H)]
| zero:ElectricOrder w μ []
| add {u v:Coeff} (a:ElectricOrder w μ u) (b:ElectricOrder w μ v):ElectricOrder w μ (u++v)
| scale (c:ℂ) {u:Coeff} (a:ElectricOrder w μ u):ElectricOrder w μ (Coeff.scale c u)

theorem electric_good (t:w.tight μ) {u:Coeff} (a:ElectricOrder M D w μ u):
    Coeff.Good u:=by
  induction a with
  | graph q x y l r i j=>exact Coeff.singleton (Term.good_scale (u:=core _ (tested x y l r _))
      (all_modes M x y l r (dressed_flight M D t q) i j) _)
  | zero=>simp [Coeff.Good]
  | add _ _ f g=>exact Coeff.append f g
  | scale c _ f=>exact Coeff.good_scale c f

end Visits
end Tower
end Model
end UV.OpticalMoment
