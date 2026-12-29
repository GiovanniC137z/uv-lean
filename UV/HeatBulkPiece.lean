import UV.HeatBulkLattice

/-! Exact conversion of a weighted sum on all nonzero signed momenta into an ordinary integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open UV.OpticalMoment.Model.Tower
namespace Lattice

def blank (f:MeanZeroMode→ℝ) (i:Site):=if h:i≠0 then f ⟨i,h⟩ else 0
def key (R:ℝ):V→Site:=Grid.tag (mesh R) 0
def lift (R:ℝ) (f:MeanZeroMode→ℝ) (q:V):=blank f (key R q)
theorem lift_m (R:ℝ) (f:MeanZeroMode→ℝ):Measurable (lift R f):=
  (measurable_of_countable _).comp (Grid.tag_measurable _ _)
theorem blank_mode (f:MeanZeroMode→ℝ) (k:MeanZeroMode):blank f k.val=f k:=by simp [blank,k.property]

variable {R:ℝ} (hr:0<R)
include hr
theorem mark_inj:Function.Injective (mark R):=by
  intro i j h
  have z:=fun a=>congrArg (fun u:V=>u a) h
  ext a
  have w:=z a
  simp only [mark,Grid.point,PiLp.add_apply,PiLp.zero_apply,add_zero,PiLp.toLp_apply] at w
  exact_mod_cast mul_left_cancel₀ (positive hr a).ne' w

theorem accounted (f:MeanZeroMode→ℝ) (hi:Integrable (lift R f)):
    HasSum (fun k=>(1/R)^4*f k) (∫ q,lift R f q):=by
  let F:=Function.extend (mark R) (blank f) (fun _=>0)
  have l (i:Site):F (mark R i)=blank f i:=(mark_inj hr).extend_apply _ _ _
  have e:(fun q=>F (Grid.chosen (mesh R) 0 q))=lift R f:=funext fun q=>l (key R q)
  have a:=Grid.accounted (positive hr) 0 F (by rw [e];exact hi)
  rw [e] at a
  have b:HasSum (fun i:Site=>(1/R)^4*blank f i) (∫ q,lift R f q):=by
    refine a.congr_fun fun i=>?_
    symm
    change (∏ j,mesh R j)*F (mark R i)=_
    rw [l]
    simp [mesh]
  have t:= (hasSum_subtype_iff_of_support_subset (s:={i:Site|i≠0})
    (f:=fun i:Site=>(1/R)^4*blank f i) (by
      intro i r
      exact fun h=>r (by simp [h,blank]))).mpr b
  exact t.congr_fun fun k=>congrArg ((1/R)^4*·) (blank_mode f k).symm

end Lattice
end Volume
end UV.HeatBulk
