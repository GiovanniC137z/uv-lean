import UV.HeatBulkRotationCost

/-! Invariance of the actual infinite Gaussian source via every finite projected characteristic function and the measurable inverse of standardization. -/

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

open ProbabilityTheory

theorem cylinder_law (s:Finset Key):
    ((white Key).map A.act).map s.restrict=(white Key).map s.restrict:=by
  haveI : IsProbabilityMeasure ((white Key).map A.act):=
    Measure.isProbabilityMeasure_map A.meas.aemeasurable
  haveI : IsProbabilityMeasure (((white Key).map A.act).map s.restrict):=
    Measure.isProbabilityMeasure_map s.measurable_restrict.aemeasurable
  haveI : IsProbabilityMeasure ((white Key).map s.restrict):=
    Measure.isProbabilityMeasure_map s.measurable_restrict.aemeasurable
  apply (MeasurableEquiv.toLp 2 (s→ℝ)).map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext u
  let f:=fun X:Sample=>WithLp.toLp 2 (s.restrict X)
  have m:Measurable f:=(PiLp.continuous_toLp 2 _).measurable.comp s.measurable_restrict
  rw [Measure.map_map (MeasurableEquiv.toLp 2 (s→ℝ)).measurable s.measurable_restrict,
    Measure.map_map (MeasurableEquiv.toLp 2 (s→ℝ)).measurable s.measurable_restrict]
  change charFun (((white Key).map A.act).map f) u=charFun ((white Key).map f) u
  rw [Measure.map_map m A.meas,charFun_apply,charFun_apply,
    integral_map (m.comp A.meas).aemeasurable (by fun_prop),integral_map m.aemeasurable (by fun_prop)]
  simp only [f,Function.comp_apply,projection]
  exact A.rotating s (crop s u)

theorem white_law :MeasurePreserving A.act (white Key) (white Key):=by
  refine ⟨A.meas,?_⟩
  have g:=Measure.isProjectiveLimit_infinitePi (fun _:Key=>gaussianReal 0 1)
  exact (g.unique (fun s=>(A.cylinder_law s).trans (g s))).symm

theorem scale (X:Sample):standardized (A.act X)=A.act (standardized X):=by
  funext i
  simp only [standardized,act]
  ring

theorem gaussian :MeasurePreserving A.act (commonGaussian 4) (commonGaussian 4):=by
  let f:Sample→Sample:=fun X i=>(√2)⁻¹*X i
  have m:Measurable f:=by unfold f;fun_prop
  have d:f ∘ standardized=id:=by
    funext X i
    simp [f,standardized]
  have h:MeasurePreserving f (white Key) (commonGaussian 4):=by
    refine ⟨m,?_⟩
    rw [←normalized_law.map_eq,Measure.map_map m normalized_law.measurable,d,Measure.map_id]
  have g:=h.comp (A.white_law.comp normalized_law)
  have r:f ∘ A.act ∘ standardized=A.act:=by
    funext X
    change f (A.act (standardized X))=_
    rw [←scale]
    exact congrFun d _
  rwa [r] at g

end Action
end Volume
end UV.HeatBulk
