import UV.OpticalEndpointBulkJoint
import UV.OpticalEndpointSourceApplication

/-! Actual measures for the physical photon choices and the two boundary weights. Each source graph retains its own positive normal variables through the boundary trace. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut
attribute [local instance] RadialCut.lawProb radial_stationary

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

structure Measured where
  source : M.SourceGraph
  bulk : Fin source.bare.n→Bool

namespace Measured
variable {M} (q : M.Measured) (w : Bool) (l : ℤ) (N : ℕ) (d : Preparation)

def term := (q.source.applyWeight w).actual q.bulk l N d

theorem absolute : (q.term w l N d).good :=
  (q.source.applyWeight w).actual_absolute q.bulk l N d

theorem bulk_graph :
    ∃ C : ℝ,0≤C ∧ ∀ v u : NormalVector,
      let F:=M.constitutive.insertion l N (q.source.applyWeight w).F (toStationary v) (toStationary u)
      let μ:=M.constitutive.selected q.bulk q.source.bare.fractions q.source.bare.ν
      Integrable F μ ∧ (∫ z,‖F z‖ ∂μ)≤‖v‖*(C*‖u‖) := by
  obtain ⟨C,c,h⟩:=(q.source.applyWeight w).physical_order q.bulk l N
  refine ⟨C,c,fun v u=>?_⟩
  simpa only [normal_norm] using h (toStationary v) (toStationary u)

end Measured

abbrev MeasuredOrders := ℕ→List M.Measured

variable (w : Bool) (l : ℤ) (N : ℕ) (d : Preparation)

def readings (A : M.MeasuredOrders) (n : ℕ) : Coeff :=
  (A n).map (fun q=>q.term w l N d)

def ground (A : M.MeasuredOrders) : ℕ→Coeff
  | 0=>[M.constitutive.angularVacuum l N d]
  | n+1=>M.readings w l N d A (n+1)

theorem readings_good (A : M.MeasuredOrders) (n : ℕ) : Good (M.readings w l N d A n) := by
  intro t ht
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
  exact q.absolute w l N d

theorem ground_good (A : M.MeasuredOrders) :
    (∀ n,Good (M.ground w l N d A n)) ∧
    0<(sum (M.ground w l N d A 0)).re ∧ (sum (M.ground w l N d A 0)).im=0 := by
  constructor
  · intro n
    cases n with
    | zero=>exact singleton (M.constitutive.vacuum_trace l N d)
    | succ n=>exact M.readings_good w l N d A (n+1)
  · simp only [ground,sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact M.constitutive.vacuum_positive l N d

end Model

end UV.OpticalMoment
