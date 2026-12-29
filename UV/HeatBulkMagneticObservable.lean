import UV.HeatBulkMagneticMeasured
import UV.HeatBulkMagneticPulse

/-! Identification of the magnetic scalar multiplier before integrating over spatial wave numbers, keeping both angular Fourier normalization factors. -/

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

theorem diagonal {T:V→V→ℝ} (l:Model.Bilinear T) (v:V) (s:ℝ):
    T (s • v) (s • v)=s^2*T v v:=by
  have z (w:V):T 0 w=0:=by
    have t:=(l 1 0 0 w).1
    simp only [smul_zero,zero_add,one_mul] at t
    linarith
  have r (w:V):T w 0=0:=by
    have t:=(l 1 0 0 w).2
    simp only [smul_zero,zero_add,one_mul] at t
    linarith
  have a:=(l s v 0 (s • v)).1
  have b:=(l s v 0 v).2
  simp only [add_zero,z,r] at a b
  rw [a,b,sq,mul_assoc]

def kernel (K:V→V→V→ℝ) (g:Window S) (q:ℝ) (k:S):=
  spatialFactor*K (join q k) (g.vector k) (g.vector k)
def signal (K:V→V→V→ℝ) (g:Window S) (q:ℝ):=∫ k,kernel K g q k
def frequency (K:V→V→V→ℝ) (g:Window S) (x:ℝ):=signal K g (√x)
def traceAt (u:Window ℝ) (f:ℝ→ℝ) (q:ℝ):=timeFactor*u.val q^2*f q

include H
theorem on_slice:
    Model.spectral K (detector u g) (detector u g) (join q k)=
      timeFactor*u.val q^2*kernel K g q k:=by
  have z:=diagonal (H.linear (join q k)) 0 0
  simp only [zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at z
  rw [Model.spectral,cosine_read,z,sine_read,diagonal (H.linear _),kernel,product_factor]
  ring

end Magnetic
end Volume
end UV.HeatBulk
