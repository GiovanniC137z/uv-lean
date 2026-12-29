import UV.HeatBulkTranslate

/-! Evaluation at each free coordinate commutes with the full infinite sum. This identifies translations without any finite-dimensional cutoff in the covariance. -/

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
namespace Fourier
open Detector Model.Run
variable (B:Box) (F:Tests) (k:MeanZeroMode) (p:V) (r:ℝ)
set_option synthInstance.maxHeartbeats 145000

def coordinate (j:Key):Input→L[ℝ] ℝ:=
  (show Input→ₗ[ℝ] ℝ from ⟨⟨fun u=>u j,fun _ _=>rfl⟩,fun _ _=>rfl⟩).mkContinuous 1
    (by intro u;rw [one_mul];exact lp.norm_apply_le_norm (by norm_num) u j)

theorem packed_read (j:Key):
    packed B F j=if j.2.1=0 then slotsAt B F j.1 j.2.2 else 0:=by
  have t:=packed_sum B F
  have b:HasSum (fun k=>wire k (slotsAt B F k) j) (packed B F j):=
    t.map (coordinate j) (coordinate j).continuous
  rw [←b.tsum_eq,tsum_eq_single j.1]
  · simp only [wire_read,true_and]
  intro l hl
  simp [wire_read,Ne.symm hl]

theorem packed_slide (h:V) (j:Key):
    packed B (shiftTests h F) j=(Action.slide B.R h).adj.act (packed B F) j:=by
  simp only [Action.act,Action.adj,Action.slide,Action.turn_neg,Real.sin_neg,
    packed_read,Action.flip,slot_shift,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  split <;> simp

end Fourier
end Volume
end UV.HeatBulk
