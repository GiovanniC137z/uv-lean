import UV.HeatBulkEvenDensity
import UV.HeatBulkBlockBounds

/-! The symmetrized density represents the actual limiting law for every pair of tests. Absolute integrability is obtained before splitting the integrals. -/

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
namespace Model.Run
variable {M:Model} {t:ℕ→Box} (G:M.Run t)
open scoped BoundedContinuousFunction
open BoundedContinuousFunction
open Fourier Testing
set_option synthInstance.maxHeartbeats 150000
open ConvexLimit
namespace Density
variable {G} (W:G.Density) {p:V} (v w:V)
variable (F H:Tests)

def K:=symmetrize W.D
theorem even (p:V):W.K (-p) v w=W.K p v w:=by
  rw [K,symmetrize,symmetrize,norm_neg,neg_neg,add_comm]
theorem combine_int:Integrable (fun p=>combine F H p (W.D p)):=by
  refine (M.bill_int F H).mono' (combine_meas F H W.D W.measurable).aestronglyMeasurable ?_
  filter_upwards [W.good] with p h
  exact le_of_tendsto (W.step_limit F H h).norm (Eventually.of_forall fun n=>W.step_le F H n h.1)
theorem spectral_int:Integrable (spectral W.K F H):=by
  have a:=W.combine_int F H
  have b:Integrable (fun p=>combine F H (-p) (W.D (-p))):=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable a
  exact ((a.add b).div_const 2).congr (ae_of_all _ fun p=>(spectral_read F H W.D p).symm)
theorem represents:⟪G.field F,G.field H⟫=∫ p,spectral W.K F H p:=by
  have a:=W.combine_int F H
  have b:Integrable (fun p=>combine F H (-p) (W.D (-p))):=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable a
  have l:=integral_neg_eq_self (fun p=>combine F H p (W.D p)) (μ:=volume)
  rw [W.exact_covariance F H]
  simp only [K,spectral_read,integral_div,integral_add a b,l]
  ring

end Density

end Model.Run
end Volume
end UV.HeatBulk
