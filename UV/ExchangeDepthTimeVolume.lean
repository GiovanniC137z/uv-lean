import UV.ExchangeDepthCrossFubini
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Ordered absolute hop times and strictly positive time gaps have exactly the same volume element, including the slab boundary conditions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def clockMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0;1,1,0;1,1,1]
def later (s : ℝ) (g : Gaps) : Gaps :=
  ![s+g 0,s+g 0+g 1,s+g 0+g 1+g 2]

def remaining (T s : ℝ) := {x : Gaps | 0<s ∧ s<x 0 ∧ x 0<x 1 ∧ x 1<x 2 ∧ x 2<T}

theorem clock_det : clockMatrix.det=1 := by
  rw [Matrix.det_fin_three]
  change (1:ℝ)*1*1-1*0*1-0*1*1+0*0*1+0*1*1-0*1*1=1
  norm_num

theorem later_preserves (s : ℝ) : MeasurePreserving (later s) volume volume := by
  have h : MeasurePreserving (Matrix.toLin' clockMatrix) volume volume := by
    refine ⟨(Matrix.toLin' clockMatrix).continuous_of_finiteDimensional.measurable,?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [clock_det]; norm_num),clock_det]
    simp
  have e : later s = (fun x : Gaps => (fun _ => s)+x) ∘ Matrix.toLin' clockMatrix := by
    funext g i
    fin_cases i <;> simp [later,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_three,
      clockMatrix,add_assoc]
  rw [e]
  exact (measurePreserving_add_left volume (fun _ : Fin 3 => s)).comp h

theorem remaining_meas (T s : ℝ) : MeasurableSet (remaining T s) := by
  by_cases p : 0<s
  · simp only [remaining,p,true_and]
    exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      ((measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)).inter
      ((measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 2)).inter
      (measurableSet_lt (measurable_pi_apply 2) measurable_const)))
  · simp [remaining,p]

theorem ordered_gaps (T s : ℝ) :
    later s ⁻¹' remaining T s = {g|chart T s g} := by
  ext g
  simp [remaining,later,chart,Fin.forall_fin_succ,and_assoc]

theorem time_chart (T s : ℝ) :
    Measure.map (later s) (volume.restrict {g|chart T s g})=volume.restrict (remaining T s) := by
  rw [←ordered_gaps,←Measure.restrict_map (later_preserves s).measurable (remaining_meas T s),
    (later_preserves s).map_eq]

end UV.BandExchange
