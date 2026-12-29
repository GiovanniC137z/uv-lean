import UV.HeatBulkRotationFrame
import UV.HeatBulkMirrorLog

/-! At each paired cutoff the projected determinant is invariant under physical translations and inversion. -/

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
open scoped Classical
namespace Action
variable (A:Action)
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

theorem shifted (X:Sample) (s:Finset MeanZeroMode) (d x:V):
    (truncated hr a (both s) ((slide R d).act X)).A x=
      (truncated hr a (both s) X).A (x+d):=by
  rw [dual_field,truncated_read]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have t:=sideband R k x d
  simp only [horizontal,vertical] at t
  simp only [slide,turn_neg,Real.sin_neg]
  linarith

theorem inverted (X:Sample) (s:Finset MeanZeroMode) (x:V):
    (truncated hr a (both s) (invert.act X)).A (-x)=
      -(truncated hr a (both s) X).A x:=by
  rw [dual_field,truncated_read,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [invert,mul_zero,add_zero,shape_read,smul_neg,map_neg,Real.cos_neg,Real.sin_neg]
  split <;> simp

def Preserves (A:Action) (hr:0<R) (ha:0<a) (e m:ℝ):Prop:=
  ∀ (s:Finset MeanZeroMode) (X:Sample),projectedWeight hr ha e m (both s) (A.act X)=
    projectedWeight hr ha e m (both s) X

theorem log_inj {b:Frame} {F G:Connection b} (l:logAt ha e m F=logAt ha e m G):
    weightAt ha e m F=weightAt ha e m G:=
  Real.log_injOn_pos (weight_pos ..) (weight_pos ..) l

include hR
theorem slides (d:V):(slide R d).Preserves hr ha e m:=by
  intro s X
  exact log_inj ha e (Charge.move (period_gap hr hR) ha e m (shifted hr X s d))

include hm in
theorem inverts:invert.Preserves hr ha e m:=by
  intro s X
  exact log_inj ha e (Mirror.invariant hr ha hm e (inverted hr X s) (period_gap hr hR))

end Action
end Volume
end UV.HeatBulk
