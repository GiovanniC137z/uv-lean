import UV.PhotonLimitLaw
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Module.WeakDual
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! A compact character space for a real test space. Only algebraic characters are needed for compactness. The actual photon samples will be continuous linear functionals. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]


def group (F:Type) [AddCommGroup F]:Set (F→Circle):=
  {x|∀ f g,x (f+g)=x f*x g}
abbrev Space (F:Type) [AddCommGroup F]:=↥(group F)
instance space_compact:CompactSpace (Space F):=by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  rw [group,setOf_forall]
  refine isClosed_iInter fun f=>?_
  rw [setOf_forall]
  exact isClosed_iInter fun g=>isClosed_eq (continuous_apply _) ((continuous_apply f).mul (continuous_apply g))

def coordinate (f:F):C(Space F,ℂ):=⟨fun x=>x.val f,by
  have a:Continuous (fun z:Circle=>(z:ℂ)):=continuous_subtype_val
  exact a.comp ((continuous_apply f).comp continuous_subtype_val)⟩
theorem coordinate_add (f g:F):coordinate (f+g)=coordinate f*coordinate g:=by
  ext1 x
  exact congrArg (fun z:Circle=>(z:ℂ)) (x.property f g)
theorem identity (x:Space F):x.val 0=1:=by
  apply mul_left_cancel (a:=x.val 0)
  rw [←x.property,add_zero,mul_one]
theorem coordinate_zero:coordinate (0:F)=1:=by
  ext1 x
  exact congrArg (fun z:Circle=>(z:ℂ)) (identity x)
theorem coordinate_neg (f:F):coordinate (-f)=star (coordinate f):=by
  ext1 x
  have h:x.val (-f)=(x.val f)⁻¹:=eq_inv_of_mul_eq_one_left (by rw [←x.property,neg_add_cancel,identity])
  change (x.val (-f):ℂ)=conj (x.val f:ℂ)
  rw [h,Circle.coe_inv_eq_conj]

end Testing
end UV.PhotonLimit
