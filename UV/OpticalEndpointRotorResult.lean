import UV.OpticalEndpointRotorGauge
import UV.OpticalEndpointRotorInsertion
import UV.OpticalEndpointRotorConnected

/-! Finite electric coefficients for the neutral sector with all dynamical spatial modes. The torus spacing, Maxwell kinetic coefficient, volume and common static momentum use one side length. -/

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

theorem constitutive_holonomy {L : ℝ} (hL : 0<L) (l : ℤ) (N : ℕ) (d : Preparation)
    (vac tested : (M.box hL).RotorOrders) (n : ℕ) :
    let D := (M.box hL).rotorOrders L l N d vac
    let A := (M.box hL).rotorCoefficients L l N d tested
    let c := sum (D 0)
    let Q := quotient c A D
    OSWickMoments noise (Rotor.scaled (T:=M.T) (L^3)) (Rotor.covariance (L^3)) ∧
    (∀ e x s t, s∈Icc (0:ℝ) M.T→t∈Icc (0:ℝ) M.T→s≤t→∀ j : Fin 3→ℤ,
      (∫ z,∏ i,omegaPhase ((j i:ℝ)*(Rotor.lifted M.T L (L^3) e x z t i-
        Rotor.lifted M.T L (L^3) e x z s i)) ∂noise)=
        (exp (-(Rotor.eigen L (L^3) e j*(t-s))):ℂ)) ∧
    (∀ q : ℤ,(∫ x in Ioc (0:ℝ) 1,omegaPhase (2*π*(q:ℝ)*x))=if q=0 then 1 else 0) ∧
    (∀ i a b,(((M.box hL).flatLoop hL l i a b).prepared L l N d).good) ∧
    0<c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  exact ⟨Rotor.full_wick M.ht (by positivity),fun e x _ _ hs ht a=>
    Rotor.rotor_heat M.ht L (by positivity) e x hs ht a,Rotor.neutral_projection,
    (M.box hL).flat_loop_good hL l N d,
    (M.box hL).rotor_coefficients L l N d vac tested n⟩

end Model

end UV.OpticalMoment
