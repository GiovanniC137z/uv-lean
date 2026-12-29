import UV.HeatBulkGramCoordinates
import UV.HeatBulkAmplitudeBound

/-! Real Fourier polarization pairing of a full matrix field. The two terms are the real cosine and sine amplitudes of each common test. -/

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

def testPrice (F H:Tests) (q:V) (j:SlotPair):=
  Lattice.coeff*(‖q‖^2)⁻¹*
    (listen q 0 (F j.1)*listen q 0 (H j.2)+listen q (π/2) (F j.1)*listen q (π/2) (H j.2))
def combine (F H:Tests) (q:V) (D:Table):=
  ∑ i:Fin 4,∑ j:Fin 4,testPrice F H q (i,j)*D (i,j)
theorem price_ct (j:SlotPair) {q:V} (z:q≠0):
    ContinuousAt (fun p=>testPrice F H p j) q:=by
  have h:‖q‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr z)
  exact (continuousAt_const.mul ((continuousAt_id.norm.pow 2).inv₀ h)).mul
    ((((listen_ct 0 _).mul (listen_ct 0 _)).add
      ((listen_ct (π/2) _).mul (listen_ct (π/2) _))).continuousAt)

theorem combine_read (q:V) (D:Table):
    combine F H q D=Lattice.coeff*(‖q‖^2)⁻¹*
      (contract D (amplitude F q 0) (amplitude H q 0)+
       contract D (amplitude F q (π/2)) (amplitude H q (π/2))):=by
  simp only [combine,testPrice,contract,amp_read,←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring

end Model
end Volume
end UV.HeatBulk
