import UV.OpticalEndpointQuotientPhysical

/-! Bare connected estimates on the Abelian physical quotient. The shared angular vacuum normalization is derived for the specified preparation at order zero. -/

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
open CircleClock UV.OmegaPolarization UV.FermionWick UV.MovingGauss
variable {L R : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

theorem omega_quotient (J : L ≃ₗᵢ[ℂ] R) (w : Bool) (l : ℤ) (N : ℕ) (d : Preparation)
    (vac tested : M.OrbitOrders L) (n : ℕ) :
    let D := M.constitutive.vacuumGraphs l N d (M.withWeight w (M.descend J vac))
    let A := M.constitutive.preparedGraphs l N d (M.withWeight w (M.descend J tested))
    let c := sum (D 0)
    let Q := quotient c A D
    0<c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  exact M.constitutive_source w l N d (M.descend J vac) (M.descend J tested) n

end Model

end UV.OpticalMoment
