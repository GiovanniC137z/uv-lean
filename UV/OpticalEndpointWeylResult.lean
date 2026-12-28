import UV.OpticalEndpointWeylOrders

/-! Apply both optical theorems after the fixed chiral unitary. The coefficient recursions use the transported signed terms themselves, on the original measure. -/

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
open UV.OmegaPolarization UV.FermionWick
variable {L R : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

theorem physical_conserving (J : L ≃ₗᵢ[ℂ] R) (N : ℕ) {v w : ℤ→RadialL2} (v0 : packet v) (w0 : packet w)
    (vac tested : M.WeylOrders L) (nz : sum (M.coefficients N v w (fun k=>(vac k).map WeylDiagram.ref) 0) ≠ 0) (n : ℕ) :
    let D := M.coefficients N v w (M.carryOrders J vac)
    let A := M.coefficients N v w (M.carryOrders J tested)
    let c := sum (D 0)
    let Q := quotient c A D
    Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  apply M.seam_calibrated_joint N v0 w0 (M.carryOrders J vac) (M.carryOrders J tested) _ n
  rwa [M.conserve_eq]

theorem physical_shifting (J : L ≃ₗᵢ[ℂ] R) (l : ℤ) (N : ℕ) (d : Preparation)
    (vac tested : M.ChangingOrders L) (n : ℕ) :
    let D := M.vacuumGraphs l N d (M.carryShifts J vac)
    let A := M.preparedGraphs l N d (M.carryShifts J tested)
    let c := sum (D 0)
    let Q := quotient c A D
    0<c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  exact M.seam_optical_shifts l N d (M.carryShifts J vac) (M.carryShifts J tested) n

theorem physical_coefficient_identity (J : L ≃ₗᵢ[ℂ] R)
    (A : M.WeylOrders L) (B : M.ChangingOrders L) (l : ℤ) (N : ℕ) (d : Preparation)
    (v w : ℤ→RadialL2) :
    M.coefficients N v w (M.carryOrders J A)=M.coefficients N v w (fun n=>(A n).map WeylDiagram.ref) ∧
    M.vacuumGraphs l N d (M.carryShifts J B)=M.vacuumGraphs l N d (fun n=>(B n).map WeylShifting.ref) ∧
    M.preparedGraphs l N d (M.carryShifts J B)=M.preparedGraphs l N d (fun n=>(B n).map WeylShifting.ref) := by
  rw [M.conserve_eq,M.shifting_eq]
  exact ⟨rfl,rfl,rfl⟩

end Model

end UV.OpticalMoment
