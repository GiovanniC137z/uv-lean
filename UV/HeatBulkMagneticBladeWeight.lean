import UV.HeatBulkMagneticCurl
import UV.HeatBulkMagneticBump

/-! The magnetic detector is the spatial curl of a one-component test. Normalize in the spatial angular Fourier measure d³k/(2π)³. -/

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

def spatialFactor:ℝ:=1/(2*π)^3
def timeFactor:ℝ:=1/(2*π)
theorem spatial_pos:0<spatialFactor:=by unfold spatialFactor;positivity
theorem time_pos:0<timeFactor:=by unfold timeFactor;positivity
theorem product_factor:Lattice.coeff=timeFactor*spatialFactor:=by
  unfold timeFactor spatialFactor Lattice.coeff;ring

namespace Window
variable (g:Window S)
def vector (k:S):V:=g.val k • blade k
def weight (k:S):=spatialFactor*‖g.vector k‖^2
theorem vector_cont:Continuous g.vector:=g.smooth.continuous.smul blade_ct
theorem vector_odd:g.vector (-k)= -g.vector k:=by rw [vector,vector,g.even,blade_neg,smul_neg]
theorem orth:⟪join q k,g.vector k⟫=0:=by rw [vector,real_inner_smul_right,blade_transverse,mul_zero]
theorem w_nn:0≤g.weight k:=mul_nonneg spatial_pos.le (sq_nonneg _)
theorem w_ct:Continuous g.weight:=continuous_const.mul (g.vector_cont.norm.pow 2)
theorem w_cpt:HasCompactSupport g.weight:=by
  apply HasCompactSupport.intro g.compact
  exact fun _ h=>by simp [weight,vector,image_eq_zero_of_notMem_tsupport h]
theorem w_int:Integrable g.weight:=g.w_ct.integrable_of_hasCompactSupport g.w_cpt
end Window

end Magnetic
end Volume
end UV.HeatBulk
