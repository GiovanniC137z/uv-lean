import UV.OpticalEndpointFrame
import UV.OpticalEndpointSlots
import UV.ExpandedFredholmAnalyticDiracCompletion

/-! A fixed unitary identification of the two rank-two bands. It exchanges the signs of beta and commutes with all spatial Clifford coefficients, independently of momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open UV.FixedShell UV.FurtherOptical UV.ExpandedFredholm Clifford
open scoped Matrix Matrix.Norms.L2Operator

def bridge : Spin := Complex.I • (beta*diracGamma5)

theorem bridge_adjoint : bridgeᴴ=bridge := by
  have a:betaᴴ=beta:=slash_adjoint _
  have b:diracGamma5ᴴ=diracGamma5:=dirac_gamma5_isHermitian
  have c:diracGamma5*beta= -(beta*diracGamma5):=dirac_gamma5_slash_anticommutes _
  rw [bridge,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,a,b,c]
  simp

theorem bridge_square : bridge*bridge=1 := by
  have c:diracGamma5*beta= -(beta*diracGamma5):=dirac_gamma5_slash_anticommutes _
  rw [bridge,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,Matrix.mul_assoc,
    ←Matrix.mul_assoc diracGamma5,c,neg_mul,Matrix.mul_assoc beta diracGamma5,
    dirac_gamma5_square,mul_one,mul_neg,beta_sq]
  simp

theorem bridge_norm : ‖bridge‖=1 := by
  have h:=Matrix.l2_opNorm_conjTranspose_mul_self bridge
  rw [bridge_adjoint,bridge_square,norm_one] at h
  nlinarith [norm_nonneg bridge]

theorem bridge_beta : bridge*beta= -(beta*bridge) := by
  have c:diracGamma5*beta= -(beta*diracGamma5):=dirac_gamma5_slash_anticommutes _
  rw [bridge,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc,c,mul_neg,smul_neg]

theorem bridge_alpha (x:Spatial) : bridge*alpha x=alpha x*bridge := by
  have c:diracGamma5*alpha x= -(alpha x*diracGamma5):=dirac_gamma5_slash_anticommutes _
  have d:beta*alpha x= -(alpha x*beta):=eq_neg_of_add_eq_zero_left (UV.FixedShell.flip x)
  rw [bridge,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc,c,mul_neg,←Matrix.mul_assoc beta,
    d,neg_mul,neg_neg,Matrix.mul_assoc]

theorem bridge_band (i:Bool) : bridge*band i=band (!i)*bridge := by
  cases i <;> simp [band,particle_expr,hole_expr,
    mul_sub,mul_add,add_mul,sub_mul,bridge_beta]
  module

theorem alpha_band (x:Spatial) (i:Bool) : alpha x*band i=band (!i)*alpha x := by
  have b:alpha x*beta= -(beta*alpha x):=eq_neg_of_add_eq_zero_right (UV.FixedShell.flip x)
  cases i <;> simp [band,particle_expr,hole_expr,
    mul_sub,mul_add,add_mul,sub_mul,b]
  module


end AllStrength

end UV.OpticalMoment
