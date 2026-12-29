import UV.PhotonLimitLattice

/-! Step interpolation of arbitrary real data on all signed nonzero modes. The integration formula holds exactly before either limit. -/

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
open UV.OpticalMoment.Model.Tower
namespace Mesh


def blank (f:Mode→ℝ) (i:Site):=if h:i≠0 then f ⟨i,h⟩ else 0
def key (R:ℝ):Spatial→Site:=Grid.tag (mesh R) 0
def lift (R:ℝ) (f:Mode→ℝ) (q:Spatial):=blank f (key R q)
theorem lift_m (R:ℝ) (f:Mode→ℝ):Measurable (lift R f):=
  (measurable_of_countable _).comp (Grid.tag_measurable _ _)
theorem blank_mode (f:Mode→ℝ) (k:Mode):blank f k.val=f k:=by simp [blank,k.property]

variable {R:ℝ} (hr:0<R)
include hr
theorem mark_inj:Function.Injective (mark R):=by
  intro i j h
  have z:=fun a=>congrArg (fun u:Spatial=>u a) h
  ext a
  have w:=z a
  rw [mark_eq,mark_eq] at w
  change mesh R a*(i a:ℝ)=mesh R a*(j a:ℝ) at w
  exact_mod_cast mul_left_cancel₀ (positive hr a).ne' w

theorem accounted (f:Mode→ℝ) (hi:Integrable (lift R f)):
    HasSum (fun k=>(1/R)^3*f k) (∫ q,lift R f q):=by
  let F:=Function.extend (mark R) (blank f) (fun _=>0)
  have l (i:Site):F (mark R i)=blank f i:=(mark_inj hr).extend_apply _ _ _
  have e:(fun q=>F (Grid.chosen (mesh R) 0 q))=lift R f:=funext fun q=>l (key R q)
  have a:=Grid.accounted (positive hr) 0 F (by rw [e];exact hi)
  rw [e] at a
  have b:HasSum (fun i:Site=>(1/R)^3*blank f i) (∫ q,lift R f q):=by
    refine a.congr_fun fun i=>?_
    symm
    change (∏ j,mesh R j)*F (mark R i)=_
    rw [l]
    simp [mesh]
  have t:= (hasSum_subtype_iff_of_support_subset (s:={i:Site|i≠0})
    (f:=fun i:Site=>(1/R)^3*blank f i) (by
      intro i r
      exact fun h=>r (by simp [h,blank]))).mpr b
  exact t.congr_fun fun k=>congrArg ((1/R)^3*·) (blank_mode f k).symm

end Mesh
end Cell
end UV.PhotonLimit
