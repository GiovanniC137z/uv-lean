import UV.ZeroAxisVariation
import Mathlib.MeasureTheory.Constructions.Pi

/-! The two orientations of a singly marked link both give centered uniform measure. A double mark retains the difference of two independent uniform fractions. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open UV.RelativeSoft UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace ContDiff
namespace UV.ThermalTrace

local instance instZeroFractionLawsMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroFractionLawsBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

local notation "V" => OSFourSpace

set_option maxHeartbeats 1800000

local notation "W" => EuclideanPlaneMomentum
local notation "E" => heatSectorCoordinates
local notation "u₁" => softLongitudinal.val
local notation "u₂" => softTransverse.val

local instance instZeroFractionLawsMeasurableSpaceEuclideanPlaneMomentum : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance instZeroFractionLawsBorelSpaceEuclideanPlaneMomentum : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

theorem one_fraction (g : ℝ → DiracMatrix) :
    (∫ t : Fin 1 → ℝ, g (t 0) ∂twoBandPathFractions 1) = ∫ x,g x ∂heatUnitLaw := by
  unfold heatUnitLaw
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (measurePreserving_funUnique (volume.restrict (Icc (0:ℝ) 1)) (Fin 1)).integral_comp' g

theorem two_fractions (g : ℝ × ℝ → DiracMatrix) :
    (∫ t : Fin 2 → ℝ, g (t 0,t 1) ∂twoBandPathFractions 2) = ∫ x,g x ∂heatContactLaw := by
  unfold heatContactLaw heatUnitLaw
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (measurePreserving_finTwoArrow (volume.restrict (Icc (0:ℝ) 1))).integral_comp' g

theorem forward_fraction (g : ℝ → DiracMatrix) :
    (∫ t : Fin 1 → ℝ, g (t 0-1/2) ∂twoBandPathFractions 1) = ∫ x,g x ∂heatCenteredLaw := by
  rw [one_fraction (fun t => g (t-1/2)),heatUnitLaw,heatCenteredLaw,
    ← intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num),
    intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_of_le (by norm_num)]
  norm_num

theorem backward_fraction (g : ℝ → DiracMatrix) :
    (∫ t : Fin 1 → ℝ, g (1/2-t 0) ∂twoBandPathFractions 1) = ∫ x,g x ∂heatCenteredLaw := by
  rw [one_fraction (fun t => g (1/2-t)),heatUnitLaw,heatCenteredLaw,
    ← intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num),
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_of_le (by norm_num)]
  norm_num

variable {σ : ℝ} (hs : 0<σ) (k : W) (t : ℝ)
include hs

theorem centered_lift :
    (∫ x, spinLift (heatWidthLocal σ 1 k (x*t)) ∂heatCenteredLaw) =
      spinLift (heatWidthFirstChord σ k t) := by
  have hc : Continuous (fun x => heatWidthLocal σ 1 k (x*t)) :=
    (local_continuous hs k).1.comp (continuous_id.mul continuous_const)
  have hi : Integrable (fun x => heatWidthLocal σ 1 k (x*t)) heatCenteredLaw :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  simpa only [heatWidthFirstChord,heatChordMoment,id_eq,pow_zero,one_smul] using
    spinLift.integral_comp_comm hi

theorem difference_lift :
    (∫ x : ℝ×ℝ, spinLift (heatWidthLocal σ 2 k ((x.1-x.2)*t)) ∂heatContactLaw) =
      spinLift (heatWidthContactChord σ k t) := by
  have hc : Continuous (fun x : ℝ×ℝ => heatWidthLocal σ 2 k ((x.1-x.2)*t)) :=
    (local_continuous hs k).2.comp (by fun_prop)
  have hi : Integrable (fun x : ℝ×ℝ => heatWidthLocal σ 2 k ((x.1-x.2)*t)) heatContactLaw := by
    rw [heatContactLaw,heatUnitLaw,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simpa only [heatWidthContactChord,heatChordMoment,pow_zero,one_smul] using
    spinLift.integral_comp_comm hi

end UV.ThermalTrace