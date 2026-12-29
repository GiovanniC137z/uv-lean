import UV.HeatBulkMagneticSmeared

/-! A common full-measure set of carrier slices and exact measurable spatial kernels for every smear. Squaring the frequency preserves the required conull assertion. -/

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

def Regular (M:Model) (K:V→V→V→ℝ) (q:ℝ):Prop:=
  ∀ᵐ k ∂volume,M.Bounds (join q k) (K (join q k))
include H
theorem regular:∀ᵐ q ∂volume,Regular M K q:=by
  have t:=split_volume.symm.quasiMeasurePreserving.ae H.full
  exact Measure.ae_ae_of_ae_prod (t.mono fun _ a=>a.2)
theorem kernel_m:Measurable (kernel K g q):=by
  have h:Measurable (fun k:S=>join q k):=split.symm.measurable.comp
    (measurable_const.prodMk measurable_id)
  exact measurable_const.mul (H.measurable.comp
    (h.prodMk (g.vector_cont.measurable.prodMk g.vector_cont.measurable)))

end Magnetic
end Volume
end UV.HeatBulk
