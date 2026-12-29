import UV.OpticalEndpointGapTrace
import UV.OpticalEndpointConnected

/-! Corollary on the exact quartic moving graph expansion. Each graph has a uniform, pre-normalization L² bound. The same positive preparation is used for the entire coefficient recursion. -/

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
variable (M : Model false)
open Gap

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff
variable (N:ℕ) (d:Gap.Trace)
abbrev MovingOrders {cal:Bool} (M:Model cal):=ℕ→List M.Unscaled

def movingGraphs (w:M.MovingOrders) (n:ℕ) : Coeff :=
  (w n).map fun q=>M.sectorTerm d N q (M.constantPhase _)

theorem moving_finite (w:M.MovingOrders) (n:ℕ) : Good (M.movingGraphs N d w n) := by
  intro t ht
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
  exact M.sector_trace d N q _

def retainedGraphs (vac:M.MovingOrders) : ℕ→Coeff
  | 0=>[M.unscaledVacuum d N]
  | n+1=>M.movingGraphs N d vac (n+1)

theorem retained_normalization (vac:M.MovingOrders) :
    (∀ n,Good (M.retainedGraphs N d vac n)) ∧
    0<(sum (M.retainedGraphs N d vac 0)).re ∧ (sum (M.retainedGraphs N d vac 0)).im=0 := by
  constructor
  · intro n
    cases n with
    | zero => exact singleton (M.trace_finite d N)
    | succ n => exact M.moving_finite N d vac (n+1)
  · simp only [retainedGraphs,sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact M.trace_positive d N

theorem seam_moving_bfv (vac tested : M.MovingOrders) (n : ℕ) :
    let D := M.retainedGraphs N d vac
    let A := M.movingGraphs N d tested
    let c := sum (D 0)
    let Q := quotient c A D
    0<c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  intro D A c Q
  obtain ⟨b,p,z⟩:=M.retained_normalization N d vac
  have a:=M.moving_finite N d tested
  have nz : c≠0:=fun h=>ne_of_gt p (congrArg Complex.re h)
  obtain ⟨q,_,g,r,_⟩:=connected_recursion b a nz n
  exact ⟨p,z,b _,a _,q,g,abs_sum _,abs_sum _,r,
    fun _ u=>finite_subtraction (fun i=> (connected_recursion b a nz i).1) u⟩

end Model

end UV.OpticalMoment
