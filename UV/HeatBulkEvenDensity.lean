import UV.HeatBulkAverageDensity
import UV.HeatBulkReflected

/-! A real Fourier pairing only sees the even part of an array. Symmetrize the density explicitly instead of assuming symmetric rounding at lattice cell boundaries. -/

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
namespace Model
variable (M:Model) (B:Box)
open Fourier
variable (k:MeanZeroMode) (v w:V)
set_option synthInstance.maxHeartbeats 150000
variable (F H:Tests)

def spectral (K:V→V→V→ℝ) (F H:Tests) (p:V):=
  Lattice.coeff*(K p (amplitude F p 0) (amplitude H p 0)+
    K p (amplitude F p (π/2)) (amplitude H p (π/2)))
def symmetrize (D:V→Table) (p v w:V):=(‖p‖^2)⁻¹*
  ((contract (D p) v w + contract (D (-p)) v w)/2)

theorem flip_both (D:Table):contract D (-v) (-w)=contract D v w:=by
  simp only [contract,PiLp.neg_apply,neg_mul_neg]
theorem spectral_read (D:V→Table) (p:V):
    spectral (symmetrize D) F H p=(combine F H p (D p)+combine F H (-p) (D (-p)))/2:=by
  rw [combine_read,combine_read,norm_neg,amp_even,amp_even,amp_odd,amp_odd,flip_both]
  unfold spectral symmetrize
  ring
theorem combine_meas (D:V→Table) (h:∀ j,Measurable (fun p=>D p j)):
    Measurable (fun p=>combine F H p (D p)):=by
  unfold combine
  refine Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>?_
  exact (show Measurable (fun p=>testPrice F H p (i,j)) from
    (measurable_const.mul ((measurable_id.norm.pow_const 2).inv)).mul
      ((((listen_ct 0 _).mul (listen_ct 0 _)).add
        ((listen_ct (π/2) _).mul (listen_ct (π/2) _))).measurable)).mul (h (i,j))

end Model
end Volume
end UV.HeatBulk
