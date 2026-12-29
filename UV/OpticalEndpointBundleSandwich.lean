import UV.OpticalEndpointArbitraryFold

/-! Rectangular compression of a summable rank-one expansion. The reduced determinant keeps exactly the same finite minors. -/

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

variable (A:Terms H) (L:H→L[ℂ]G) (R:G→L[ℂ]H)

def compress : Terms G where
  I:=A.I
  v i:=R.adjoint (A.v i)
  u i:=L (A.u i)
  cost:=by
    refine (A.cost.mul_left (‖R.adjoint‖*‖L‖)).of_nonneg_of_le (fun i=>by positivity) fun i=>?_
    refine (mul_le_mul (R.adjoint.le_opNorm _) (L.le_opNorm _) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring

theorem expansion (x:H) : HasSum (fun i=>⟪A.v i,x⟫ • A.u i) (A.op x) := by
  have h:=(ContinuousLinearMap.apply ℂ H x).hasSum (nuclear_operator_summable A.v A.u A.cost).hasSum
  exact h

theorem compress_op (x:G) : (compress A L R).op x=L (A.op (R x)) := by
  apply (expansion (compress A L R) x).unique
  convert (expansion A (R x)).mapL L using 1
  funext i
  simp only [compress,ContinuousLinearMap.adjoint_inner_left,map_smul]

theorem compress_det : (compress A L R).det=(A.left (R.comp L)).det := by
  unfold Terms.det schurNuclearDet
  refine tsum_congr fun t=>congrArg Matrix.det ?_
  funext i j
  simp only [compress,Terms.left,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply]

theorem compress_same (h:∀ x,R (L (A.op x))=A.op x) : (compress A L R).det=A.det := by
  rw [compress_det]
  apply Terms.ext_det
  rw [Terms.left_op]
  exact ContinuousLinearMap.ext h

end Magnetic

end UV.OpticalMoment
