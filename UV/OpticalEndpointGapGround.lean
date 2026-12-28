import UV.OpticalEndpointGapKernel

/-! A lower bound on the actual neutral ground mode from the Green identity, retaining its two distinct boundary orders. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

open private UV.OpticalPairVolume.outerSol from UV.NeutralTipGreen
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

theorem mode_pos {r : ℝ} (h : r∈Ioo (0:ℝ) 1) : 0<mode r :=
  neutral_first_regular_mode.2.2.2.1 r h

theorem energy_pos : 0<energy :=
  sq_pos_of_pos (pi_pos.trans neutral_first_regular_mode.1.1)

theorem green_eigen {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    Integrable (fun s=>energy*neutralGreen r s*mode s) radialMeasure ∧
    (∫ s,energy*neutralGreen r s*mode s ∂radialMeasure)=mode r := by
  constructor
  · have c : Continuous (fun s=>energy*neutralGreen r s*mode s) := by
      have e : Continuous (neutralGreen r) := by
        unfold neutralGreen UV.OpticalPairVolume.outerSol
        fun_prop (disch:=intro s; exact (lt_max_of_lt_left hr.1).ne')
      exact (continuous_const.mul e).mul (continuous_neutral_eigenfunction _)
    exact (c.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · have a := (neutral_ground_green_transition hr).2
    change (∫ s in (0:ℝ)..1,energy*neutralGreen r s*mode s/mode r)=1 at a
    rw [intervalIntegral.integral_of_le zero_le_one,integral_div,
      div_eq_iff (mode_pos hr).ne',one_mul] at a
    exact a

def overlap := ∫ s,energy*(wall s/3)*mode s ∂radialMeasure

theorem overlap_positive : 0<overlap := by
  let f:=fun s=>energy*(wall s/3)*mode s
  have c : Continuous f := by
    have e:=continuous_neutral_eigenfunction neutralFrequency
    unfold f wall mode
    fun_prop
  have i : Integrable f radialMeasure:=(c.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have p (s : ℝ) (h : s∈Ioo (0:ℝ) 1) : 0<f s :=
    mul_pos (mul_pos energy_pos (div_pos (wall_pos h) (by norm_num))) (mode_pos h)
  apply (integral_pos_iff_support_of_nonneg_ae (radial_in.mono fun s hs=>(p s hs).le) i).mpr
  have h : Function.support f =ᵐ[radialMeasure] univ := by
    filter_upwards [radial_in] with s hs
    exact propext (iff_true_intro (show s∈Function.support f from (p s hs).ne'))
  rw [measure_congr h]
  simp [radialMeasure]

theorem ground_control {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) : wall r≤overlap⁻¹*mode r := by
  rw [←div_eq_inv_mul,le_div_iff₀ overlap_positive,overlap,←integral_const_mul]
  refine le_trans ?_ (green_eigen hr).2.le
  refine integral_mono_of_nonneg ?_ (green_eigen hr).1 ?_
  · filter_upwards [radial_in] with s hs
    have a:=energy_pos
    have b:=wall_pos hr
    have c:=wall_pos hs
    have d:=mode_pos hs
    positivity
  filter_upwards [radial_in] with s hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (green_both hr hs).1 energy_pos.le) (mode_pos hs).le)
  exact le_of_eq (by ring)

end Gap

end UV.OpticalMoment
