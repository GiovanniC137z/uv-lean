import UV.OpticalEndpointArbitraryFold
import UV.ExpandedFredholmAnalyticInjective

/-! A trivial fixed space gives a two-sided resolvent. Pointwise forms used for the triangular factorization. -/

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

variable (A:Terms H)

theorem live_of_fixed (h:∀ x,A.op x=x→x=0) : A.live := by
  apply nuclear_identity_sub_isUnit_of_injective _ _ A.cost
  intro x y a
  change x-A.op x=y-A.op y at a
  apply sub_eq_zero.mp
  apply h
  rw [map_sub]
  rw [show A.op x-A.op y=x-y-((x-A.op x)-(y-A.op y)) by abel,a,sub_self,sub_zero]

omit [CompleteSpace H] in
theorem undo (a:A.live) (x:H) : A.res (x-A.op x)=x :=
  DFunLike.congr_fun (A.left_inverse a) x

omit [CompleteSpace H] in
theorem live_fixed (a:A.live) (x:H) (h:A.op x=x) : x=0 := by
  have e:=undo A a x
  rw [h,sub_self,map_zero] at e
  exact e.symm

omit [CompleteSpace H] in
theorem reflects_id (a:A.live) (x:H) (h:A.op x=0) : A.res x=x := by
  simpa only [h,sub_zero] using undo A a x

theorem independent (B:Terms H) (a:A.live) (h:∀ x,A.op (B.op x)=0) :
    (A.plus B).det=A.det*B.det := by
  rw [Terms.relative A _ _ (A.right a)]
  apply congrArg (A.det*·)
  apply Terms.ext_det
  rw [Terms.left_op]
  exact ContinuousLinearMap.ext fun x=>reflects_id A a _ (h x)


end Magnetic

end UV.OpticalMoment
