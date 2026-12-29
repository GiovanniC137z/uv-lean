import UV.OpticalEndpointArbitraryJointCost
import UV.OpticalEndpointArbitraryReference

/-! Finite electric coefficients, their quotient after the radial average, and the connected subtractions use one positive zero-charge reference. -/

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


variable {I:Type} [DecidableEq I] [Countable I] (b:M.CarrierBasis I)
open UV.FixedShell (Term Coeff)
open UV.FixedShell.Coeff
variable (R:M.SlabState)

def coupledActs (w:M.MovingOrders) (n:ℕ) : Coeff := (w n).map (M.dressedTerm b R)
def coupledVac (vac:M.MovingOrders) : ℕ→Coeff
  | 0=>[M.fullVacuum b R]
  | n+1=>M.coupledActs b R vac (n+1)

theorem coupled_good (w:M.MovingOrders) (n:ℕ) : Good (M.coupledActs b R w n) := by
  intro t ht
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
  exact M.dressed_absolute b R q

theorem dressed_connected (vac tested:M.MovingOrders) (n:ℕ) :
    let D:=M.coupledVac b R vac
    let A:=M.coupledActs b R tested
    let c:=sum (D 0)
    let Q:=quotient c A D
    0<c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      c*sum (Q n)+(∑ i:Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ F,Polynomial Q F→Good F ∧ ‖sum F‖≤FixedShell.Coeff.weight F := by
  intro D A c Q
  obtain ⟨h,u,v⟩:=M.full_positive b R
  have t:c=(M.fullVacuum b R).value:=by
    simp only [c,D,coupledVac,sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have r:∀ m,Good (D m):=by
    rintro (_|m)
    · exact singleton h
    · exact M.coupled_good b R vac (m+1)
  have s:∀ m,Good (A m):=M.coupled_good b R tested
  have a:0<c.re:=t.symm ▸ u
  have e:c≠0:=fun eq=>ne_of_gt a (congrArg Complex.re eq)
  obtain ⟨q,_,k,y,_⟩:=connected_recursion r s e n
  exact ⟨a,t.symm ▸ v,r _,s _,q,k,y,fun _ m=>finite_subtraction
    (fun i=>(connected_recursion r s e i).1) m⟩

end Model

end UV.OpticalMoment
