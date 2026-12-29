import UV.OpticalEndpointBundleLive
import UV.OpticalEndpointBundleSandwich

/-! Split a nuclear operator at a time cut. Retain both diagonal blocks and the upper right block. This triangular part has precisely the product determinant. -/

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

structure Cut (H G:Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  L:H→L[ℂ]G
  R:H→L[ℂ]G
  l:G→L[ℂ]H
  r:G→L[ℂ]H
  ll:∀ x,l (L x)=x
  rr:∀ x,r (R x)=x
  lr:∀ x,l (R x)=0
  rl:∀ x,r (L x)=0

variable (C:Cut H G) (A B:Terms H) (F:Terms G)

def triangle := (compress B C.R C.r).plus (F.left (C.L.comp C.l))

theorem triangle_op (x:G) :
    (triangle C B F).op x=C.R (B.op (C.r x))+C.L (C.l (F.op x)) := by
  rw [triangle,Terms.plus_op,Terms.left_op,ContinuousLinearMap.add_apply,compress_op]
  rfl

theorem triangle_det (b:B.live) (f:∀ x,C.l (F.op (C.L x))=A.op x) :
    (triangle C B F).det=A.det*B.det := by
  have e:(compress B C.R C.r).live := by
    apply live_of_fixed
    intro x h
    rw [compress_op] at h
    have p:=congrArg C.r h
    rw [C.rr] at p
    rw [live_fixed B b _ p,map_zero,map_zero] at h
    exact h.symm
  have m:(compress F C.l C.L).det=A.det := by
    apply Terms.ext_det
    exact ContinuousLinearMap.ext fun x=>(compress_op ..).trans (f x)
  unfold triangle
  rw [independent _ _ e,←compress_det,m,compress_same _ _ _ (fun _=>C.rr _),mul_comm]
  intro x
  rw [compress_op,Terms.left_op,ContinuousLinearMap.mul_apply,ContinuousLinearMap.comp_apply,
    C.rl,map_zero,map_zero]

theorem triangle_live (a:A.live) (b:B.live)
    (f:∀ x,C.l (F.op (C.L x))=A.op x) : (triangle C B F).live := by
  apply live_of_fixed
  intro x h
  rw [triangle_op] at h
  have p:=congrArg C.r h
  rw [map_add,C.rr,C.rl,add_zero] at p
  rw [live_fixed B b _ p,map_zero,map_zero,zero_add] at h
  have e:A.op (C.l (F.op x))=C.l (F.op x):=by rw [←f,h]
  rw [live_fixed A a _ e,map_zero] at h
  exact h.symm


end Magnetic

end UV.OpticalMoment
