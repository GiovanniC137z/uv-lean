import UV.RelativisticFlightTowerDivision
import UV.RelativisticFlightTowerResponse

/-! Internal mass tower with independent optical visits. The common denominator, thermodynamic limit and neutral response all use the same unmarked hop. -/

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

open Hop UV.FixedShell
theorem carrier_mass_visits_uv :
    HasProd (fun k=>D.Z M (M.charged k)) (Z M D) ∧ 0<Z M D ∧
    (∀ {vac tested:ℕ→Coeff},
      (∀ i,ElectricOrder M D (ports M D) (portLaw State) (vac (i+1)))→
      (∀ i,ElectricOrder M D (ports M D) (portLaw State) (tested i))→
        ∀ m,Conclusion M D vac tested m) ∧
    Integrable (D.freeLog M) ∧
    (∀ {J:Type} {l:Filter J} [l.IsCountablyGenerated] (Δ:J→Fin 3→ℝ)
      (z:J→S), (∀ j i,0<Δ j i)→(∀ i,Tendsto (fun j=>Δ j i) l (𝓝 0))→
        Tendsto (fun j=>log (D.box M (Δ j) (z j))/boxVolume (Δ j)) l
          (𝓝 ((∫ x,D.freeLog M x)/(2*π)^3))) ∧
    (∀ (P:S) (i j:State),
      IsLeast (range (fun k:S=>MassTower.energy (D.mass M i) k+MassTower.energy (D.mass M j) (P-k)))
        (√(‖P‖^2+(D.mass M i+D.mass M j)^2))) ∧
    (∀ v:Field,D.response M v univ=ENNReal.ofReal (‖v‖^2)) ∧
    (∀ (v:Field) (P:S),P≠0→sector (fun _=>(1:ℤ)) v 0→sector M.momentum v P→
      ∀ᵐ z ∂D.response M v,√(‖P‖^2+4*M.m^2)≤z):=
  ⟨determinant M D,D.box_pos ..,fun h k=>visits_orders M D h k,D.bulk_log M,
    D.pressure M,D.free_threshold M,D.total_response M,D.neutral_response M⟩

end Visits
end Tower
end Model
end UV.OpticalMoment
