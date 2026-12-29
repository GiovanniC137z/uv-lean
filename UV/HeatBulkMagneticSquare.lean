import UV.HeatBulkMagneticRegular
import Mathlib.MeasureTheory.Function.Jacobian

/-! Only the null set of excluded frequencies is mapped by the squaring function. No unjustified substitution of an almost-everywhere bound at a prescribed frequency is made. -/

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
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)

include H in
theorem regular_squared:∀ᵐ x:ℝ ∂volume,0<x→Regular M K (√x):=by
  let E:= {q:ℝ|¬Regular M K q}
  have b:volume E=0:=ae_iff.mp (regular H)
  have d:DifferentiableOn ℝ (fun q:ℝ=>q^2) E:=(differentiable_id.pow 2).differentiableOn
  have h:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d b
  rw [ae_iff]
  refine measure_mono_null (fun x g=>?_) h
  change ¬(0<x→Regular M K (√x)) at g
  push Not at g
  exact ⟨√x,g.2,sq_sqrt g.1.le⟩

end Magnetic
end Volume
end UV.HeatBulk
