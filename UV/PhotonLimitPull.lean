import UV.PhotonLimitTranslate
import UV.PhotonLimitDerivatives

/-! Real transformations on one sector plane. Time reflection fixes each spatial vector, hence preserves the sign of the magnetic curl. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000


def mirrorTime:Event≃L[ℝ] Event:=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ Spatial)
def reflect:Profile→L[ℝ] Profile:=SchwartzMap.compCLMOfContinuousLinearEquiv ℝ mirrorTime
theorem reflect_read (f:Profile) (x:Event):reflect f (turn x)=f x:=by
  change f (- -x.1,x.2)=f x
  rw [neg_neg]
theorem reflect_d (f:Profile) (i:Fin 3):d i (reflect f)=reflect (d i f):=by
  ext x
  have s:=((f.hasFDerivAt (mirrorTime x)).comp x
    (mirrorTime.toContinuousLinearMap.hasFDerivAt (x:=x))).fderiv
  change fderiv ℝ (⇑f ∘ ⇑mirrorTime) x (0,(axis i).val)=
    fderiv ℝ f (mirrorTime x) (0,(axis i).val)
  rw [s,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (mirrorTime x) (- (0:ℝ),(axis i).val)=_
  rw [neg_zero]

def Preserves (L:Profile→L[ℝ] Profile):Prop:=∀ f i,d i (L f)=L (d i f)
theorem Preserves.helmholtz {L:Profile→L[ℝ] Profile} (h:Preserves L) (f:Profile):
    helm (L f)=L (helm f):=by
  simp only [helm_eq,h _ _,map_sub]
theorem Preserves.commute {L:Profile→L[ℝ] Profile} (h:Preserves L) (f:Profile):
    restore (L f)=L (restore f):=by
  simp only [restore_eq,h.helmholtz]
theorem shift_preserves (h:Event):Preserves (Tempered.shift h):=
  fun f i=>Tempered.shift_d f h (0,(axis i).val)
theorem reflection_preserves:Preserves reflect:=reflect_d

def translate (h:Event) (f:Tests):Tests:=fun i=>Tempered.shift h (f i)
def reverseTime (f:Tests):Tests:=fun i=>reflect (f i)
theorem reflect_curl (f:Tests):curl (reverseTime f)=reverseTime (curl f):=by
  funext i
  simp only [curl,reverseTime,reflect_d,map_sub]

end Family
end Cell
end UV.PhotonLimit
