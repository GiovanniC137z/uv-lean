import UV.OpticalEndpointArbitraryVariation
import UV.NativeScoreTrace

/-! Both inverse identities and the operator derivative along a nuclear direction. The parameter is a mark, independent of the size of the physical hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

open UV.ExpandedFredholm
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Terms
variable (A B:Terms H)

def live := IsUnit (1-A.op)
def res := Ring.inverse (1-A.op)
def path (z:ℂ) := A.plus (B.scaled z)

theorem path_op (z:ℂ) : (A.path B z).op=A.op+z • B.op := by
  rw [path,plus_op,scaled_op]

theorem path_zero : (A.path B 0).op=A.op := by
  simp [path_op]

theorem path_det : (A.path B 0).det=A.det :=
  ext_det _ _ (A.path_zero B)

omit [CompleteSpace H] in
theorem right (h:A.live) : (1-A.op)*A.res=1:=Ring.mul_inverse_cancel _ h

omit [CompleteSpace H] in
theorem left_inverse (h:A.live) : A.res*(1-A.op)=1:=Ring.inverse_mul_cancel _ h

theorem relative_to (h:A.live) :
    B.det=A.det*((B.plus (A.scaled (-1))).left A.res).det := by
  rw [←relative A _ _ (A.right h)]
  apply ext_det
  rw [plus_op,plus_op,scaled_op,neg_one_smul]
  abel

theorem path_res (h:A.live) :
    HasDerivAt (fun z=>(A.path B z).res) (A.res*B.op*A.res) 0 := by
  have u:IsUnit (1-(A.path B 0).op):=by rw [path_zero];exact h
  have d:HasDerivAt (fun z=>1-(A.path B z).op) (-B.op) 0 := by
    simp_rw [path_op]
    simpa only [one_smul,id_eq] using
      (((hasDerivAt_id (0:ℂ)).smul_const B.op).const_add A.op).const_sub (1:H→L[ℂ]H)
  have r:=UV.NativeScore.inverse_variation (D:=fun z=>1-(A.path B z).op) u d
  simpa only [path_zero,mul_neg,neg_mul,neg_neg,res] using r

def traceForm : (H→L[ℂ]H)→L[ℂ]ℂ :=
  ∑' i,(innerSL ℂ (A.v i)).comp (ContinuousLinearMap.apply ℂ H (A.u i))

theorem trace_mark (R:H→L[ℂ]H) : A.traceForm R=(A.left R).tr := by
  let f i: (H→L[ℂ]H)→L[ℂ]ℂ :=
    (innerSL ℂ (A.v i)).comp (ContinuousLinearMap.apply ℂ H (A.u i))
  have s:Summable f := by
    apply Summable.of_norm
    refine A.cost.of_nonneg_of_le (fun _=>norm_nonneg _) ?_
    intro i
    refine (f i).opNorm_le_bound (by positivity) ?_
    intro T
    change ‖⟪A.v i,T (A.u i)⟫‖≤_
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
  exact (ContinuousLinearMap.apply ℂ ℂ R).map_tsum s

end Terms

end AllStrength

end UV.OpticalMoment
