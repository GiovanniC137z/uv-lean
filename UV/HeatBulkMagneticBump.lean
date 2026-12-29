import UV.HeatBulkMagneticSplit
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Real smooth even frequency windows can be localized inside any symmetric open neighborhood of a pair of frequencies. -/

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
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000

open Metric
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
structure Window (E:Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val:E→ℝ
  smooth:ContDiff ℝ ∞ val
  compact:HasCompactSupport val
  even:∀ x,val (-x)=val x

theorem localize {U:Set E} (a:IsOpen U) (s:∀ x:E,x∈U→-x∈U) {x:E} (b:x∈U):
    ∃ g:Window E,0<g.val x ∧ ∀ y,g.val y≠0 → y∈U:=by
  obtain ⟨r,h,w⟩:=Metric.isOpen_iff.mp a x b
  let f:ContDiffBump x:=⟨r/2,r,by positivity,by linarith⟩
  have p:HasCompactSupport (fun y=>f (-y)):=f.hasCompactSupport.comp_homeomorph (Homeomorph.neg E)
  let g:Window E:=⟨fun y=>f y+f (-y),f.contDiff.add (f.contDiff.comp contDiff_id.neg),
    f.hasCompactSupport.add p,fun y=>by simp [add_comm]⟩
  have v (y:E) (e:f y≠0):y∈U:=by
    apply w
    have t:y∈Function.support f:=e
    rw [f.support_eq] at t
    exact t
  refine ⟨g,?_,fun y h=>?_⟩
  · change 0<f x+f (-x)
    rw [f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)]
    exact add_pos_of_pos_of_nonneg one_pos f.nonneg
  by_cases r:f y=0
  · have u:f (-y)≠0:=fun l=>h (by simp [g,r,l])
    simpa using s _ (v (-y) u)
  exact v y r

end Magnetic
end Volume
end UV.HeatBulk
