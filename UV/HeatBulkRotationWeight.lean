import UV.HeatBulkRotationPanel
import UV.HeatBulkRotationLaw

/-! Passing through paired cutoffs to the exact density. Translation and inversion preserve the normalized interacting probability on the full Gaussian sample space. -/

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

open PhotonLimit
theorem embedding:MeasurableEmbedding A.act:=
  A.meas.measurableEmbedding (Function.LeftInverse.injective (g:=A.adj.act) A.inverse)

variable (p:A.Preserves hr ha e m)
include p hR

theorem same_weight :
    ∀ᵐ X ∂commonGaussian 4,(density hr hR ha m e).f (A.act X)=(density hr hR ha m e).f X:=by
  have l:=projected_limit hr ha hR e m
  have d:=density_eq (m:=m) hr hR ha e
  filter_upwards [d,l,A.gaussian.quasiMeasurePreserving.ae d,A.gaussian.quasiMeasurePreserving.ae l]
    with X h x g y
  rw [←g,←h]
  exact tendsto_nhds_unique ((y.comp full).congr fun s=>p s X) (x.comp full)

theorem tilted :
    MeasurePreserving A.act (density hr hR ha m e).lawMeasure (density hr hR ha m e).lawMeasure:=by
  let W:=density hr hR ha m e
  let f:=fun X=>ENNReal.ofReal (W.f X/W.mass)
  have h:Measurable f:=(W.meas.div_const _).ennreal_ofReal
  refine ⟨A.meas,?_⟩
  ext s hs
  rw [Measure.map_apply A.meas hs,Weight.lawMeasure,withDensity_apply _ (A.meas hs),
    withDensity_apply _ hs]
  have t:=setLIntegral_map (μ:=commonGaussian 4) hs h A.meas
  rw [A.gaussian.map_eq] at t
  refine Eq.trans ?_ t.symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (A.same_weight hr hR ha e p)] with X hX
  exact congrArg (fun t=>ENNReal.ofReal (t/W.mass)) hX.symm

end Action
end Volume
end UV.HeatBulk
