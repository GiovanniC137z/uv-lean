import UV.OpticalEndpointOrderedVacuum
import UV.OpticalEndpointHopResult

/-! Finite electric orders, vacuum division and connected subtractions after the common radial average. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping
open UV.FixedShell (Term Coeff)
open UV.FixedShell.Coeff
variable (R:M.SlabState) (small:2*|M.g|<M.m)

abbrev TimeOrders := ℕ→List M.TimeSample

def timeGraphs (w:M.TimeOrders) (n:ℕ) : Coeff :=
  (w n).map (M.timeTerm R small)

theorem time_graphs_good (w:M.TimeOrders) (n:ℕ) : Good (M.timeGraphs R small w n) := by
  intro t ht
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
  exact M.time_finite R small q

def timeReference (w:M.TimeOrders) : ℕ→Coeff
  | 0=>[M.timeVacuum R]
  | n+1=>M.timeGraphs R small w (n+1)

theorem time_positive (w:M.TimeOrders) :
    (∀ n,Good (M.timeReference R small w n)) ∧
    0<(sum (M.timeReference R small w 0)).re ∧ (sum (M.timeReference R small w 0)).im=0 := by
  constructor
  · intro n
    cases n with
    | zero => exact singleton (M.time_vacuum_good R small)
    | succ n => exact M.time_graphs_good R small w (n+1)
  · simp only [timeReference,sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact (M.time_vacuum_value R small).2

theorem time_connected (vac tested : M.TimeOrders) (n : ℕ) :
    let D := M.timeReference R small vac
    let A := M.timeGraphs R small tested
    let c := sum (D 0)
    let Q := quotient c A D
    0<c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  intro D A c Q
  obtain ⟨b,p,z⟩:=M.time_positive R small vac
  have t:=M.time_graphs_good R small tested
  have nz : c≠0:=fun h=>ne_of_gt (p) (congrArg Complex.re h)
  obtain ⟨q,_,g,r,_⟩:=connected_recursion b t nz n
  exact ⟨p,z,b _,t _,q,g,abs_sum _,abs_sum _,r,
    fun _ u=>finite_subtraction (fun i=> (connected_recursion b t nz i).1) u⟩

end Model

end UV.OpticalMoment
