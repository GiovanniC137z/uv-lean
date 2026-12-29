import UV.OpticalEndpointArbitraryPairing

/-! A single spatial derivative costs one inverse heat width. Doubling the width controls every displacement uniformly, including the winding sum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength


def gaussian (s:ℝ) (z:Spatial) := exp (-((4*s^2)⁻¹*‖z‖^2))
def size (s:ℝ) := ((4*π*s^2)^(3/2:ℝ))⁻¹

theorem size_double (s:ℝ) : size s=8*size (2*s) := by
  unfold size
  rw [mul_pow,←mul_assoc,show (4*π)*2^2*s^2=2^2*(4*π*s^2) by ring,
    Real.mul_rpow (by positivity:0≤(2:ℝ)^2) (by positivity),
    show ((2:ℝ)^2)^(3/2:ℝ)=8 by
      rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),show ((2:ℕ):ℝ)*(3/2)=((3:ℕ):ℝ) by norm_num,
        Real.rpow_natCast];norm_num]
  ring

theorem compare_gaussian {s:ℝ} (hs:0<s) (z:Spatial) :
    gaussian s z≤gaussian (2*s) z ∧
    (‖z‖/(2*s))*gaussian s z≤gaussian (2*s) z := by
  let u:=‖z‖/s
  have h:gaussian (2*s) z=exp (3*u^2/16)*gaussian s z:=by
    rw [gaussian,gaussian,←exp_add]
    congr 1
    unfold u
    field_simp
    ring
  have k:=add_one_le_exp (3*u^2/16)
  have e:‖z‖/(2*s)=u/2:=by unfold u;ring
  rw [h,e]
  have p:0≤gaussian s z:=(exp_pos _).le
  exact ⟨le_mul_of_one_le_left p (by nlinarith [sq_nonneg u]),
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (3*u-4)]) p⟩

theorem wider_density {s:ℝ} (hs:0<s) (z:Spatial) :
    twoBandDisplacementDensity s z≤8*twoBandDisplacementDensity (2*s) z ∧
    ‖z‖/(2*s^2)*twoBandDisplacementDensity s z≤8*s⁻¹*twoBandDisplacementDensity (2*s) z := by
  change size s*gaussian s z≤8*(size (2*s)*gaussian (2*s) z) ∧
    ‖z‖/(2*s^2)*(size s*gaussian s z)≤8*s⁻¹*(size (2*s)*gaussian (2*s) z)
  have h:0≤size (2*s):=by unfold size;positivity
  rw [size_double]
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (compare_gaussian hs z).1 h) (by norm_num)
  · convert mul_le_mul_of_nonneg_left (compare_gaussian hs z).2
      (by positivity:0≤8*s⁻¹*size (2*s)) using 1 <;> ring


end AllStrength

end UV.OpticalMoment
