import UV.HeatBulkStationary

/-! Equality of all bounded weakly continuous observations determines the joint law of any two readings and commutes with pulling back the test space. -/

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
open scoped BoundedContinuousFunction
namespace Agreement
variable {D P:Law} {Y:State D Tests} {Z:State P Tests}
set_option synthInstance.maxHeartbeats 150000

def Same (Y:State D Tests) (Z:State P Tests):Prop:=∀ g:Observation Tests,Y.observe g=Z.observe g
def two (Y:State D Tests) (F H:Tests) (s:D.Ω):= (Y.z s F,Y.z s H)
theorem two_m (F H:Tests):Measurable (two Y F H):=(Y.measurable F).prodMk (Y.measurable H)

theorem Same.map (h:Same Y Z) (F H:Tests):
    D.μ.map (two Y F H)=P.μ.map (two Z F H):=by
  let U:FiniteMeasure (ℝ×ℝ):=⟨D.μ.map (two Y F H),inferInstance⟩
  let V':FiniteMeasure (ℝ×ℝ):=⟨P.μ.map (two Z F H),inferInstance⟩
  suffices U=V' from congrArg (fun l:FiniteMeasure (ℝ×ℝ)=>(l:Measure (ℝ×ℝ))) this
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro g
  change (∫ r,g r ∂D.μ.map (two Y F H))=∫ r,g r ∂P.μ.map (two Z F H)
  rw [integral_map (two_m _ _).aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map (two_m _ _).aemeasurable g.continuous.measurable.aestronglyMeasurable]
  exact h (g.compContinuous ⟨fun z=>(z F,z H),
    (WeakDual.eval_continuous F).prodMk (WeakDual.eval_continuous H)⟩)

theorem Same.pull (h:Same Y Z) (T:Tests→L[ℝ] Tests):Same (Y.pull T) (Z.pull T):=by
  intro g
  exact h (g.compContinuous ⟨fun z=>(z:Tests→L[ℝ] ℝ).comp T,
    WeakDual.continuous_of_continuous_eval (fun f=>WeakDual.eval_continuous (T f))⟩)

end Agreement
end Volume
end UV.HeatBulk
