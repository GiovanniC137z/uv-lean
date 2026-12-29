import UV.OpticalEndpointInfiniteSoftCoeff
import UV.OpticalEndpointFrame

/-! The spatial character on the selected plane. Its endpoint difference is a unit-segment integral with the unit direction of the photon. Rooting does not change the spatial momentum injected by a test. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open scoped RealInnerProductSpace

def phase (k x : Spatial) := Complex.exp ((⟪k,x⟫_ℝ:ℂ)*Complex.I)
theorem phase_norm (k x : Spatial) : ‖phase k x‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_sum (k x y : Spatial) : phase k (x+y)=phase k x*phase k y := by
  simp only [phase,inner_add_right,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_scale (k x : Spatial) (s : ℝ) :
    phase k (s • x)=UV.openingFourierWave ⟪k,x⟫_ℝ s := by
  rw [phase,real_inner_smul_right,UV.openingFourierWave,Complex.ofReal_mul,mul_comm (s:ℂ)]

theorem phase_slide (k x y a : Spatial) (s : ℝ) :
    phase k ((x+a)+s • ((y+a)-(x+a))) =
      phase k a*phase k (x+s • (y-x)) := by
  rw [add_sub_add_right_eq_sub,add_right_comm x a,phase_sum,mul_comm]

theorem wave_derivative (a s : ℝ) :
    HasDerivAt (UV.openingFourierWave a) (((a:ℂ)*Complex.I)*UV.openingFourierWave a s) s := by
  have h:=(((Complex.ofRealCLM.hasDerivAt (x:=s)).const_mul (a:ℂ)).mul_const Complex.I).cexp
  simpa only [UV.openingFourierWave,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one,
    mul_comm (Complex.exp _)] using h

theorem wave_step (a : ℝ) :
    UV.openingFourierWave a 1-1=((a:ℂ)*Complex.I)*∫ s in (0:ℝ)..1,UV.openingFourierWave a s := by
  have g:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun s _=>wave_derivative a s)
    ((continuous_const.mul (UV.opening_fourier_wave_continuous a)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at g
  simpa [show UV.openingFourierWave a 0=1 by simp [UV.openingFourierWave]] using g.symm

def shiftMark (k x d : Spatial) :=
  ((⟪(Clifford.bearing k).val,d⟫_ℝ:ℂ)*Complex.I)*
    ∫ s in (0:ℝ)..1,phase k (x+s • d)

theorem phase_difference (k x d : Spatial) :
    phase k (x+d)-phase k x=(‖k‖:ℂ)*shiftMark k x d := by
  have a : ⟪k,d⟫_ℝ=‖k‖*⟪(Clifford.bearing k).val,d⟫_ℝ := by
    rw [←real_inner_smul_left,Clifford.polar]
  have z : phase k d=UV.openingFourierWave ⟪k,d⟫_ℝ 1 := by
    simpa only [one_smul] using phase_scale k d 1
  rw [phase_sum,z,←mul_sub_one,wave_step,shiftMark]
  simp_rw [phase_sum,phase_scale]
  rw [intervalIntegral.integral_const_mul]
  rw [a,Complex.ofReal_mul]
  ring

end ContinuousLoop

end UV.OpticalMoment
