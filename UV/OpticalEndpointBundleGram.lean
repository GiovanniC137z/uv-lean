import UV.OpticalEndpointBundleRelaySum

/-! Mixed Gram Fredholm determinant on a spatial basis. Its term for the empty set is one. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic

open UV.ExpandedFredholm AllStrength
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G:Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

open SlabKernel
variable {J:Type} [DecidableEq J] (d:HilbertBasis J ℂ H) (A B:H→L[ℂ]H)

def gramMinor (s:Finset J) := Matrix.det (fun i j:s=>⟪B (d i),A (d j)⟫)
def mixed := ∑' s:Finset J,gramMinor d A B s

variable (a:Summable (fun i=>‖A (d i)‖^2)) (b:Summable (fun i=>‖B (d i)‖^2))
include a b

def bridgeTerms (a:Summable (fun i=>‖A (d i)‖^2)) (b:Summable (fun i=>‖B (d i)‖^2)) : Terms H :=
  Terms.fold d (-A) B.adjoint (by simpa only [ContinuousLinearMap.neg_apply,norm_neg] using a)
    (square_adjoint_columns d B b)

theorem bridge_op (x:H) : (bridgeTerms d A B a b).op x= -A (B.adjoint x) := by
  rw [bridgeTerms,Terms.fold_op,ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply]

theorem bridge_det : (bridgeTerms d A B a b).det=mixed d A B := by
  unfold Terms.det schurNuclearDet mixed
  refine tsum_congr fun s=>congrArg Matrix.det ?_
  funext i j
  simp only [bridgeTerms,Terms.fold,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.neg_apply,inner_neg_right,neg_neg]


end Magnetic

end UV.OpticalMoment
