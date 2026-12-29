import UV.PhotonLimitBeamPair

/-! Spatial derivatives only. Inverting the measurement profile by a polynomial differential operator preserves the positive time half-space. Magnetic tests use the real spatial curl. -/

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


def d (i:Fin 3):Profile→L[ℝ] Profile:=SchwartzMap.pderivCLM ℝ (0,(axis i).val)
def helm:Profile→L[ℝ] Profile:=ContinuousLinearMap.id ℝ Profile -
  (d 0).comp (d 0) - (d 1).comp (d 1) - (d 2).comp (d 2)
def restore:Profile→L[ℝ] Profile:=helm.comp (helm.comp helm)
abbrev Tests:=Fin 3→Profile
def curl (f:Tests):Tests:=fun i=>d (i+1) (f (i+2))-d (i+2) (f (i+1))
theorem deriv_eq (i:Fin 3) (f:Profile) (x:Event):
    d i f x=fderiv ℝ f x (0,(axis i).val):=rfl
theorem helm_eq (f:Profile):helm f=f-d 0 (d 0 f)-d 1 (d 1 f)-d 2 (d 2 f):=rfl
theorem restore_eq (f:Profile):restore f=helm (helm (helm f)):=rfl

def Future (f:Tests):Prop:=∀ i,forward (f i)

variable {f g:Profile}
theorem forward.diff (h:forward f) (i:Fin 3):forward (d i f):=by
  intro x a
  have e:(⇑f)=ᶠ[𝓝 x] (fun _=>0):=by
    filter_upwards [(continuous_fst.tendsto x).eventually (gt_mem_nhds a)] with y b
    exact h _ b
  rw [deriv_eq,e.fderiv_eq,fderiv_const_apply]
  rfl
theorem forward.minus (h:forward f) (k:forward g):forward (f-g):=by
  intro x a
  change f x-g x=0
  rw [h _ a,k _ a,sub_zero]
theorem forward.apply_helm (h:forward f):forward (helm f):=
  ((h.minus ((h.diff 0).diff 0)).minus ((h.diff 1).diff 1)).minus ((h.diff 2).diff 2)
theorem forward.restore (h:forward f):forward (restore f):=
  h.apply_helm.apply_helm.apply_helm

theorem Future.curl {f:Tests} (h:Future f):Future (curl f):=
  fun _=>((h _).diff _).minus ((h _).diff _)

end Family
end Cell
end UV.PhotonLimit
