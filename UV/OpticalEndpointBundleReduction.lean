import UV.OpticalEndpointBundleSandwich
import UV.OpticalEndpointBundleLive

/-! Reduce the remaining determinant to the interface space using the left inverse of the decaying boundary injection. -/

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

variable (T F:Terms G) (B:Terms H)

theorem interface_det (h:T.live) (Y:H→L[ℂ]G) (D Z:G→L[ℂ]H)
    (i:∀ x,D (Y x)=x) (f:∀ x,F.op x-T.op x=Y (Z x))
    (b:∀ x,Z (T.res (Y x))=B.op x) : F.det=T.det*B.det := by
  let A:=F.plus (T.scaled (-1))
  have e (x:G):A.op x=Y (Z x):=by
    simp only [A,Terms.plus_op,Terms.scaled_op,neg_one_smul,←sub_eq_add_neg,ContinuousLinearMap.sub_apply,f]
  let Q:=compress A D (T.res.comp Y)
  have p:Q.det=B.det:=by
    apply Terms.ext_det
    apply ContinuousLinearMap.ext
    intro x
    rw [show Q=compress A D (T.res.comp Y) from rfl,compress_op,e,i,ContinuousLinearMap.comp_apply,b]
  rw [Terms.relative_to T F h,←p,show Q=compress A D (T.res.comp Y) from rfl,compress_det]
  apply congrArg (T.det*·)
  apply Terms.ext_det
  change (A.left T.res).op=_
  rw [Terms.left_op,Terms.left_op]
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.mul_apply,e,ContinuousLinearMap.comp_apply,i]


end Magnetic

end UV.OpticalMoment
