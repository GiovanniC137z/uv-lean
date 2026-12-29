import UV.RelativisticFlightTowerFactor

/-! A slab gluing theorem for absolutely summable exit rows. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Factor
open UV.ExpandedFredholm
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G:Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (C:Cut H G) (A B:Terms H) (F:Terms G)
variable {S₀:Type} [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] [CompleteSpace S₀]
  (U V:H→L[ℂ]H) (J:S₀→L[ℂ]H) (W N:H→L[ℂ]S₀)


theorem gluing (Q:Terms H) (P:Terms S₀) {I:Type} [DecidableEq I] (i:HilbertBasis I ℂ S₀)
    (a:A.live) (b:B.live) (q:Q.live) (d:Summable fun k=>‖W.adjoint (i k)‖)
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
  have sum:Summable (fun k=>‖(W.comp g).adjoint (i k)‖):=by
    rw [ContinuousLinearMap.adjoint_comp]
    exact (d.mul_left _).of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>g.adjoint.le_opNorm _)
  apply cut_det T F P i (C.R.comp J) (W.comp g) sum t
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

end Factor
end Tower
end Model
end UV.OpticalMoment
