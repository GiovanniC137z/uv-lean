import UV.HeatBulkCylinder

/-! The anisotropic Maxwell form inequalities in physical units for every source of finite free variance, with the original unexpanded weight. -/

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


variable (p:weak a hm e<1) (u:Sample) (hu:Summable fun i=>u i^2)
include hr ha p hu
theorem series (b:Bool):Summable (fun i=>rate a R hm e u i b):=by
  apply (hu.div_const (1-weak a hm e)).of_nonneg_of_le
  · intro i
    have l:=(cost_le hr ha hm e i.1).trans_lt p
    have f:=cost_pos hm e (a:=a) (R:=R) i.1
    unfold rate
    split <;>apply div_nonneg (sq_nonneg _) <;>linarith
  intro i
  have l:=cost_le hr ha hm e i.1
  have f:=cost_pos hm e (a:=a) (R:=R) i.1
  unfold rate
  apply div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr p)
  split <;>linarith

include hR in
theorem exact_form:
    (∑' i,rate a R hm e u i true)≤observed hr ha m e u ∧
    observed hr ha m e u≤∑' i,rate a R hm e u i false:=by
  have y:=((variance_cont (actual_meas hr hR ha e m) (exact_dom hr ha e m)).tendsto
      (isonormal normalized_law u)).comp (summand_summable normalized_law u hu).hasSum
  constructor
  · apply le_of_tendsto_of_tendsto' (series hr ha hm e p u hu true).hasSum y
    intro s
    exact (cylinder_bounds hr hR ha hm e p u s).1.trans_eq (variance_ae _ (partial_ae normalized_law u s)).symm
  apply le_of_tendsto_of_tendsto' y (series hr ha hm e p u hu false).hasSum
  intro s
  exact (variance_ae _ (partial_ae normalized_law u s)).trans_le (cylinder_bounds hr hR ha hm e p u s).2

end Volume
end UV.HeatBulk
