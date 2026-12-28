import UV.OpticalEndpointCircleNormalize
import UV.OpticalEndpointCircleSample

/-! All electric orders with a shifting angle. The zeroth vacuum coefficient is the actual strict diagonal sum. No independent denominator or lower-bound hypothesis is supplied. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

variable (l : ℤ) (N : ℕ) (d : Preparation)

def vacuumGraphs (vac : M.GraphOrders) : ℕ→Coeff
  | 0=>[M.angularVacuum l N d]
  | n+1=>M.preparedGraphs l N d vac (n+1)

theorem angular_normalization (vac : M.GraphOrders) :
    (∀ n,Good (M.vacuumGraphs l N d vac n)) ∧
    0<(sum (M.vacuumGraphs l N d vac 0)).re ∧ (sum (M.vacuumGraphs l N d vac 0)).im=0 := by
  constructor
  · intro n
    cases n with
    | zero => exact singleton (M.vacuum_trace l N d)
    | succ n => exact M.prepared_good l N d vac (n+1)
  · simp only [vacuumGraphs,sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact M.vacuum_positive l N d

theorem seam_optical_shifts (vac tested : M.GraphOrders) (n : ℕ) :
    let D := M.vacuumGraphs l N d vac
    let A := M.preparedGraphs l N d tested
    let c := sum (D 0)
    let Q := quotient c A D
    0<c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  intro D A c Q
  obtain ⟨b,p,z⟩:=M.angular_normalization l N d vac
  have a:=M.prepared_good l N d tested
  have nz : c≠0:=fun h=>ne_of_gt p (congrArg Complex.re h)
  obtain ⟨q,_,g,r,_⟩:=connected_recursion b a nz n
  exact ⟨p,z,b _,a _,q,g,abs_sum _,abs_sum _,r,
    fun _ u=>finite_subtraction (fun i=> (connected_recursion b a nz i).1) u⟩

end Model

end UV.OpticalMoment
