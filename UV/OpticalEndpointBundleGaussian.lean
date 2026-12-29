import UV.OpticalEndpointArbitraryWiden
import UV.OpticalEndpointGapYoung

/-! One extra Gaussian widening absorbs every finite power of the dimensionless displacement, uniformly over all lifts. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


open UV.MovingChargedDepth AllStrength

def gain (n:ℕ):=8*((n.factorial:ℝ)*exp 3)
theorem gain_nn (n:ℕ) : 0≤gain n := by unfold gain;positivity

theorem gaussian_power {s:ℝ} (hs:0<s) (z:Spatial) (n:ℕ) :
    twoBandDisplacementDensity s z*(1+‖z‖/s)^n ≤ gain n*twoBandDisplacementDensity (2*s) z := by
  let u:=‖z‖/s
  have a:0≤u:=by unfold u;positivity
  have h:gaussian (2*s) z=exp (3*u^2/16)*gaussian s z:=by
    rw [gaussian,gaussian,←exp_add]
    congr 1
    unfold u
    field_simp
    ring
  have e: (1+u)^n ≤ ((n.factorial:ℝ)*exp 3)*exp (3*u^2/16):=by
    have x:=pow_div_factorial_le_exp (1+u) (by positivity) n
    rw [div_le_iff₀ (by positivity),mul_comm] at x
    rw [mul_assoc,←exp_add]
    apply x.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg (3*u-8)]
  change AllStrength.size s*gaussian s z*_≤gain n*(AllStrength.size (2*s)*gaussian (2*s) z)
  rw [h,size_double,gain]
  have c:0≤8*AllStrength.size (2*s)*gaussian s z:=by
    unfold AllStrength.size gaussian;positivity
  exact (mul_le_mul_of_nonneg_left e c).trans_eq (by ring)


end Magnetic

end UV.OpticalMoment
