import UV.HeatBulkNormLimit

/-! The operator obtained from covariances is the unique continuous symmetric extension of the deterministic zero-field Hessian. The identification is first made on every finite Fourier subspace. -/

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


theorem entry_limit (x y:Input):
    Tendsto (fun e=>⟪quotient hr hR ha hm e x,y⟫) (𝓝[≠] 0) (𝓝 ⟪limitOp hr hR ha hm x,y⟫):=by
  have c:Continuous (fun T:End=>⟪T x,y⟫):=by fun_prop
  exact (c.tendsto _).comp (norm_limit hr hR ha hm)

theorem symmetric (x y:Input):
    ⟪limitOp hr hR ha hm x,y⟫=⟪x,limitOp hr hR ha hm y⟫:=by
  rw [real_inner_comm (limitOp hr hR ha hm y) x]
  refine tendsto_nhds_unique (entry_limit hr hR ha hm x y)
    ((entry_limit hr hR ha hm y x).congr fun f=>?_)
  rw [symmetry,real_inner_comm]

theorem op_identity (t:Finset Key) (v:Sample):
    ⟪limitOp hr hR ha hm (trunc t v),trunc t v⟫=jacobi (m:=m) hr ha t v:=by
  have h:=((entry_limit hr hR ha hm (trunc t v) (trunc t v)).sub_const
    (jacobi (m:=m) hr ha t v)).abs
  have b:=(limit_zero (constant a hm)).mul_const (‖trunc t v‖^2)
  rw [zero_mul] at b
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto h b ?_
  filter_upwards [small a hm] with f l
  exact residual hr hR ha hm f l.1 l.2 t v

theorem unique_operator (B:End) (s:∀ x y,⟪B x,y⟫=⟪x,B y⟫)
    (h:∀ t v,⟪B (trunc t v),trunc t v⟫=jacobi (m:=m) hr ha t v):
    B=limitOp hr hR ha hm:=by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply Operator.sharp _ le_rfl
  · intro x y
    rw [sub_apply,sub_apply,inner_sub_left,inner_sub_right,s,symmetric]
  intro x
  rw [zero_mul]
  have c:Continuous (fun u=>|⟪(B-limitOp hr hR ha hm) u,u⟫|):=by fun_prop
  refine le_of_tendsto' ((c.tendsto _).comp (trunc_limit x)) fun t=>?_
  simp only [Function.comp_apply,sub_apply,inner_sub_left,h,op_identity,sub_self,abs_zero,le_refl]

end Volume
end UV.HeatBulk
