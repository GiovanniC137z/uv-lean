import UV.OpticalEndpointBundleReduction
import UV.OpticalEndpointBundleTriangle

/-! Fredholm gluing across a cut of arbitrary spatial multiplicity. The two opposite propagation signs give a minus sign in the residual operator and a plus sign in the interface determinant. -/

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

variable (C:Cut H G) (A B:Terms H) (F:Terms G)
variable {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  (U V:H→L[ℂ]H) (J:S→L[ℂ]H) (W N:H→L[ℂ]S)

def across := V.comp C.l-J.comp (N.comp C.r)

theorem gluing (Q:Terms H) (P:Terms S) (D:H→L[ℂ]S)
    (a:A.live) (b:B.live) (q:Q.live) (d:∀ x,D (J x)=x)
    (u:∀ x,A.op x=U (V x)) (v:∀ x,Q.op x=V (U x))
    (s:∀ x,F.op x=C.L (U (across C V J N x))+
        C.R (B.op (C.r x)+J (W (across C V J N x))))
    (p:∀ x,P.op x= - W (Q.res (J (N (B.res (J x)))))) :
    F.det=A.det*B.det*P.det := by
  let T:=triangle C B F
  let g:=across C V J N
  have f (x:G):C.l (F.op x)=U (g x):=by rw [s,map_add,C.ll,C.lr,add_zero]
  have h (x:H):C.l (F.op (C.L x))=A.op x:=by
    rw [f,u]
    simp only [g,across,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      C.ll,C.rl,map_zero,sub_zero]
  have t:=triangle_live C A B F a b h
  rw [←triangle_det C A B F b h]
  apply interface_det T F P t (C.R.comp J) (D.comp C.r) (W.comp g)
  · intro x
    simp only [ContinuousLinearMap.comp_apply,C.rr,d]
  · intro x
    rw [show T.op x=_ from triangle_op C B F x,f,s,map_add C.R]
    change C.L (U (g x)) + (C.R (B.op (C.r x))+C.R (J (W (g x)))) -
      (C.R (B.op (C.r x))+C.L (U (g x)))=C.R (J (W (g x)))
    abel
  intro x
  let w:=T.res (C.R (J x))
  have e:w-T.op w=C.R (J x):=DFunLike.congr_fun (T.right t) _
  rw [show T.op w=_ from triangle_op C B F w,f] at e
  have z:=congrArg C.r e
  rw [map_sub,map_add,C.rr,C.rl,add_zero,C.rr] at z
  have y:=congrArg C.l e
  rw [map_sub,map_add,C.lr,C.ll,zero_add,C.lr,sub_eq_zero] at y
  have m:C.r w=B.res (J x):=(undo B b _).symm.trans (congrArg B.res z)
  have j:g w-Q.op (g w)= -J (N (B.res (J x))):=by
    rw [v,←y]
    change V (C.l w)-J (N (C.r w))-V (C.l w)=_
    rw [m,sub_right_comm,sub_self,zero_sub]
  change W (g w)=_
  rw [p,←map_neg,←map_neg,←j,undo Q q]


end Magnetic

end UV.OpticalMoment
