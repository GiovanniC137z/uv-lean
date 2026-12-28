import UV.OpticalEndpointBulkOdd

/-! The odd full-line Fourier integral at ξ equals −2i times the unnormalized sine integral at 2πξ. The reflected half is taken before squaring. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open UV.OpticalBulk
open scoped FourierTransform SchwartzMap
namespace NormalPacket
variable (H : NormalPacket)

def character (ξ y : ℝ) := Complex.exp (↑(-2*π*ξ*y)*Complex.I)

theorem character_c (ξ : ℝ) : Continuous (character ξ) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id)).mul continuous_const)

theorem difference (ξ y : ℝ) :
    character ξ y-character ξ (-y)=(-2*Complex.I)*(sin (2*π*ξ*y):ℂ) := by
  have d : -2*π*ξ*y= -(2*π*ξ*y) := by ring
  rw [character,character,mul_neg,d,neg_neg,Complex.ofReal_neg,Complex.ofReal_sin,
    Complex.sin]
  linear_combination (Complex.exp (-↑(2*π*ξ*y) * Complex.I) -
    Complex.exp (↑(2*π*ξ*y) * Complex.I)) * Complex.I_sq

theorem cycles (ξ : ℝ) :
    𝓕 H.oddSchwartz ξ=(-2*Complex.I)*(sineIntegral H.h (2*π*ξ):ℂ) := by
  have c : Continuous (fun y=>(H.h y:ℂ)):=Complex.continuous_ofReal.comp H.smooth.continuous
  have k : HasCompactSupport (fun y=>(H.h y:ℂ)):=H.compact.comp_left Complex.ofReal_zero
  have a : Integrable (fun y=>character ξ y*(H.h y:ℂ)) :=
    ((character_c ξ).mul c).integrable_of_hasCompactSupport k.mul_left
  have b : Integrable (fun y=>character ξ y*(H.h (-y):ℂ)) :=
    ((character_c ξ).mul (c.comp continuous_neg)).integrable_of_hasCompactSupport
      (k.comp_homeomorph (Homeomorph.neg ℝ)).mul_left
  have d : Integrable (fun y=>character ξ (-y)*(H.h y:ℂ)) :=
    (((character_c ξ).comp continuous_neg).mul c).integrable_of_hasCompactSupport k.mul_left
  have neg:=reflect_integral (fun y=>character ξ y*(H.h (-y):ℂ))
  simp only [neg_neg] at neg
  rw [Real.fourierIntegral_eq']
  have g (y : ℝ) : Complex.exp (↑(-2*π*inner ℝ y ξ)*Complex.I) • H.oddSchwartz y=
      character ξ y*(H.h y:ℂ)-character ξ y*(H.h (-y):ℂ) := by
    change _ • ((H.h y-H.h (-y):ℝ):ℂ)=_
    rw [RCLike.inner_apply,starRingEnd_apply,star_trivial,smul_eq_mul,Complex.ofReal_sub,mul_sub]
    simp only [character,mul_assoc]
  simp_rw [g]
  rw [integral_sub a b,←neg,←integral_sub a d,sineIntegral,←integral_complex_ofReal,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [←sub_mul,difference,Complex.ofReal_mul]
  ring

end NormalPacket

end UV.OpticalMoment
