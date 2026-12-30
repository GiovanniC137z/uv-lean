import UV.AxialBridgeDiagonal

/-! Pointwise control by the genuine neutral ground state in the heat kernel. This keeps the half-density factor r⁴. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialBridge

open UV.OpticalPairVolume UV.NeutralTipCharge UV.OpticalCurrentCone UV.OpticalMoment.RadialCut
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.OpticalMoment (law)
open ProbabilityTheory
local notation "μ" => radialMeasure
local notation "J" => Ioo (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
attribute [local instance] lawProb
variable {r s h b t u T : ℝ}


open private UV.OpticalPairVolume.heatRow UV.OpticalPairVolume.heat_row_read
  from UV.NeutralTipHeatKernel
open private UV.OpticalPairVolume.groundNormalizer from UV.NeutralTipComplexTransfer
open UV.ChargedBridge
open scoped ComplexInnerProductSpace

def lossFactor (t : ℝ) := exp (-(t/2*neutralFrequency^2))

theorem prepared_heat (ht : 0<t) :
    neutralFriedrichsHeat (t/2) neutralPreparedMode = lossFactor t • neutralPreparedMode := by
  rw [neutralPreparedMode,ContinuousLinearMap.map_smul_of_tower,neutral_ground_fixed_time (half_pos ht)]
  exact smul_comm _ _ _

theorem ground_floor (ht : 0<t) :
    ∀ᵐ r ∂μ,ENNReal.ofReal ((lossFactor t*(r^2*neutralProfile r))^2) ≤ diagonal t r := by
  filter_upwards [UV.OpticalPairVolume.heat_row_read (t/2) neutralPreparedMode,
    Lp.coeFn_smul (lossFactor t) neutralPreparedMode,neutral_prepared_mode_coe] with r h1 h2 h3
  rw [prepared_heat ht,h2,Pi.smul_apply,h3,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul] at h1
  change ((lossFactor t:ℝ):ℂ)*((r^2*neutralProfile r:ℝ):ℂ)=_ at h1
  rw [←Complex.ofReal_mul] at h1
  have h := norm_inner_le_norm (𝕜:=ℂ) (UV.OpticalPairVolume.heatRow (t/2) r) neutralPreparedMode
  rw [neutral_prepared_mode_unit,mul_one,←h1,Complex.norm_real,Real.norm_eq_abs] at h
  rw [diagonal_coe]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

def insertion (r : ℝ) := ENNReal.ofReal ((r^8)⁻¹)

theorem insertion_m : Measurable insertion := by unfold insertion;fun_prop

theorem divergent_power (hb : 0<b) :
    (∫⁻ r in Ioo (0:ℝ) b,ENNReal.ofReal ((r^4)⁻¹))=⊤ := by
  by_contra h
  have hi := (lintegral_ofReal_ne_top_iff_integrable (show Measurable (fun r : ℝ => (r^4)⁻¹) by fun_prop).aestronglyMeasurable
    (ae_of_all _ (fun (r:ℝ) => show 0 ≤ (r^4)⁻¹ by positivity))).mp h
  have hr : IntegrableOn (fun r : ℝ => r^(-4:ℝ)) (Ioo 0 b) := by
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [rpow_neg hr.1.le,show (4:ℝ)=(↑(4:ℕ)) by norm_num,rpow_natCast]
  have hh := (intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp hr
  norm_num at hh

end UV.AxialBridge
