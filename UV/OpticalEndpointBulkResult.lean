import UV.OpticalEndpointBulkOrders
import UV.OpticalEndpointBulkVacuum
import UV.OpticalEndpointBulkConserved
import UV.OpticalEndpointBulkRapid

/-! Both boundary sources with the additional free bulk block. Connected subtractions and the logarithm use the same strictly positive unmarked transfer, without a series limit. -/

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

theorem constitutive_bulk (w : Bool) (l : ℤ) (N : ℕ) (d : Preparation) (vac tested : M.MeasuredOrders) (n : ℕ) :
    let D := M.ground w l N d vac
    let A := M.readings w l N d tested
    let c := sum (D 0)
    let Q := quotient c A D
    0<c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  intro D A c Q
  obtain ⟨b,p,z⟩:=M.ground_good w l N d vac
  have a:=M.readings_good w l N d tested
  have nz : c≠0:=fun h=>ne_of_gt p (congrArg Complex.re h)
  obtain ⟨q,_,g,r,_⟩:=connected_recursion b a nz n
  exact ⟨p,z,b _,a _,q,g,abs_sum _,abs_sum _,r,
    fun _ u=>finite_subtraction (fun i=> (connected_recursion b a nz i).1) u⟩

end Model

end UV.OpticalMoment
