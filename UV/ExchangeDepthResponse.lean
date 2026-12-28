import UV.ExchangeDepthLog

/-! The real functions of a=e² which remain after removing precisely the factors (i e)^j from the two source derivatives. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable (M : Model) (B : SlabProbe M.T)

def stripped (j : ℕ) (x : ℝ) : ℝ :=
  realJet (retrace M B (orders M.T)) j x -
    (realJet (quad M B false) j x+realJet (quad M B true) j x) -
    (1/2:ℝ)*realJet (independent (single M B)) j x

theorem strip_zero (j : ℕ) (e : ℝ) : logJet M B j e 0=(stripped M B j (e^2):ℂ) := by
  simp [logJet,stripped,at_zero]

theorem log_insertion (j : ℕ) (e b : ℝ) :
    HasDerivAt (logJet M B j e) (Complex.I*e*logJet M B (j+1) e b) b := by
  have d := insertion _ (full_light _ (retrace_full M B (orders M.T))) j e b
  have x (f : Bool) := insertion _ (quad_light M B f) j e b
  have p := insertion _ (full_light _ (lower_full M B)) j e b
  convert (d.sub ((x false).add (x true))).sub (p.const_mul (1/2:ℂ)) using 1
  unfold logJet
  ring

theorem first_source (e b : ℝ) :
    HasDerivAt (connected M B e) (Complex.I*e*logJet M B 1 e b) b :=
  (log_insertion M B 0 e b).sub_const _

theorem second_source (e b : ℝ) :
    HasDerivAt (deriv (connected M B e)) (-(e:ℂ)^2*logJet M B 2 e b) b := by
  rw [show deriv (connected M B e) = fun u => Complex.I*e*logJet M B 1 e u from
    funext fun u => (first_source M B e u).deriv]
  convert (log_insertion M B 1 e b).const_mul (Complex.I*e) using 1
  rw [←mul_assoc,←sq,mul_pow,Complex.I_sq]
  ring

theorem response_coefficients (e : ℝ) :
    fourthHop M B e 0-secondHop M B e 0^2/2 = (stripped M B 0 (e^2):ℂ) ∧
    deriv (deriv (connected M B e)) 0 = -(e:ℂ)^2*(stripped M B 2 (e^2):ℂ) := by
  rw [←log_fourth,(second_source M B e 0).deriv,strip_zero,strip_zero]
  exact ⟨rfl,rfl⟩

end UV.BandExchange
