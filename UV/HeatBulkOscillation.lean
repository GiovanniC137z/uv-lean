import UV.HeatBulkCoefficient

/-! Two arbitrary weak nonzero charges give a uniform operator norm Cauchy estimate. The deterministic Hessian cancels before the closure step. -/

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

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

open scoped Classical
open ContinuousLinearMap


theorem oscillation {f:ℝ} (w:weak a hm e≤1/8) (ne:e≠0) (r:weak a hm f≤1/8) (nf:f≠0):
    dist (quotient hr hR ha hm e) (quotient hr hR ha hm f)≤
      constant a hm*e^2+constant a hm*f^2:=by
  rw [dist_eq_norm]
  have n:=constant_nn (a:=a) hm
  apply Operator.sharp _ (by positivity)
  · intro x y
    rw [sub_apply,sub_apply,inner_sub_left,inner_sub_right,symmetry,symmetry]
  intro x
  let T:=quotient hr hR ha hm e-quotient hr hR ha hm f
  have c:Continuous (fun u=>|⟪T u,u⟫|):=by fun_prop
  have d:Continuous (fun u:Input=>(constant a hm*e^2+constant a hm*f^2)*‖u‖^2):=by fun_prop
  refine le_of_tendsto_of_tendsto' ((c.tendsto _).comp (trunc_limit x))
    ((d.tendsto _).comp (trunc_limit x)) fun t=>?_
  simp only [Function.comp_apply,T,sub_apply,inner_sub_left,add_mul]
  apply (abs_sub_le _ (jacobi (m:=m) hr ha t x) _).trans
  exact add_le_add (residual hr hR ha hm e w ne t x)
    ((abs_sub_comm ..).le.trans (residual hr hR ha hm f r nf t x))

theorem small (a:ℝ) (hm:0<m):∀ᶠ e in 𝓝[≠] (0:ℝ),weak a hm e≤1/8 ∧ e≠0:=by
  have c:Continuous (weak a hm):=by unfold weak;fun_prop
  have d:weak a hm 0<1/8:=by norm_num [weak]
  filter_upwards [self_mem_nhdsWithin,(c.continuousWithinAt (x:=0)).eventually (gt_mem_nhds d)]
    with e he h
  exact ⟨h.le,he⟩

end Volume
end UV.HeatBulk
