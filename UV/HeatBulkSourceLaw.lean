import UV.HeatBulkSourceCut

/-! Removing both the mode projection and the exponential cap gives the Gaussian proxy for every direction in the complete free Hilbert space. -/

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

open PhotonLimit
open scoped Classical
variable (u:Input)

include hR
theorem full_exp (w:weak a hm e<1) (t:ℝ):
    ExpBound (density hr hR ha m e).law (photon hr hR ha m e u) t
      (exp (t^2*‖u‖^2/(1-weak a hm e)/2)):=by
  have l:Tendsto (fun d=>SlabPhoton.cost d u) atTop (𝓝 (‖u‖^2)):=slot_sum u
  have c:Continuous (priceTilt t (weak a hm e)):=by unfold priceTilt;fun_prop
  refine uncap (exp_pos _).le fun j=>?_
  exact cap_limit (fun d=>projected_meas hr hR ha e m (cutset d))
    (fun d=>projected_dom hr ha e m (cutset d)) (to_density hr hR ha e)
    (density hr hR ha m e) rfl (exhaust u) ((c.tendsto _).comp l)
    (capped_cont t j) (capped_le t j) (fun d=>cut_exp hr hR ha hm e u w d t j)

end Volume
end UV.HeatBulk
