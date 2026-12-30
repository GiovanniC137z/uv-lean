import UV.OpticalEndpointCircleBisection

/-! The symmetric density of a neutral radial transition relative to its actual stationary ground law. -/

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


open private UV.OpticalPairVolume.preparedWeight UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_balance
  UV.OpticalPairVolume.transitionDensity UV.OpticalPairVolume.transition_density_measurable
  UV.OpticalPairVolume.transition_density_point UV.OpticalPairVolume.density_lintegral_compose
  UV.OpticalPairVolume.density_row UV.OpticalPairVolume.measurable_density_row
  from UV.NeutralTipGroundKernel

def P (t r s : ℝ) := UV.OpticalPairVolume.transitionDensity t r s
def rho (r : ℝ) := UV.OpticalPairVolume.preparedWeight r
def D (t r s : ℝ) := P t r s /rho s

theorem rho_measure : law=radialMeasure.withDensity rho :=
  UV.OpticalPairVolume.prepared_weight_measure
theorem rho_m : Measurable rho := UV.OpticalPairVolume.prepared_weight_measurable
theorem rho_lt (r) : rho r ≠ ⊤ := ENNReal.ofReal_ne_top
theorem rho_pos (hr : r∈J) : 0<rho r := by
  have hp := neutral_profile_normalized.2.1 r hr
  have hh := hr.1
  exact ENNReal.ofReal_pos.mpr (by positivity)

theorem radial : ∀ᵐ r ∂μ,r∈J := by
  rw [radial_measure_eq_open]
  exact ae_restrict_mem measurableSet_Ioo

theorem stationary : ∀ᵐ r ∂law,r∈J := by
  rw [rho_measure]
  exact (withDensity_absolutelyContinuous _ _).ae_le radial

theorem D_m (t : ℝ) : Measurable (Function.uncurry (D t)) :=
  (UV.OpticalPairVolume.transition_density_measurable t).div (rho_m.comp measurable_snd)

theorem D_symm (t : ℝ) (hr : r∈J) (hs : s∈J) : D t r s=D t s r := by
  have he : rho r*P t r s=rho s*P t s r :=
    UV.OpticalPairVolume.prepared_weight_balance t hr hs
  unfold D
  exact (ENNReal.div_eq_div_iff (rho_pos hr).ne' (rho_lt r) (rho_pos hs).ne' (rho_lt s)).mpr he

theorem step_density (h : ℝ) (hr : r∈J) :
    neutralGroundKernel h r=radialMeasure.withDensity (P h r) :=
  UV.OpticalPairVolume.density_row h hr

theorem P_m (t r : ℝ) : Measurable (P t r) := UV.OpticalPairVolume.measurable_density_row t r

theorem cycle_step (hh : 0<h) (ht : 0<t) (hr : r∈J) (hs : s∈J) :
    (∫⁻ x,D t x s ∂neutralGroundKernel h r)=D (h+t) r s := by
  have hm : Measurable (fun x => P t x s) :=
    (UV.OpticalPairVolume.transition_density_measurable t).comp (measurable_id.prodMk measurable_const)
  have he : (∫⁻ x,P h r x*P t x s ∂μ)=P (h+t) r s :=
    UV.OpticalPairVolume.density_lintegral_compose hh ht hr hs
  have mq : Measurable (fun x => D t x s) := (D_m t).comp (measurable_id.prodMk measurable_const)
  rw [step_density h hr,lintegral_withDensity_eq_lintegral_mul _ (P_m h r) mq]
  simp only [Pi.mul_apply,D,div_eq_mul_inv,←mul_assoc]
  rw [lintegral_mul_const _ ((P_m h r).mul hm),he]

theorem P_in (t : ℝ) (hr : r∈J) (hs : s∈J) :
    P t r s=ENNReal.ofReal (neutralGroundTransition t r s) :=
  UV.OpticalPairVolume.transition_density_point t hr hs

theorem outside (t : ℝ) (hr : r∉J ∨ s∉J) : D t r s=0 := by
  have h : (r,s)∉J ×ˢ J := fun e => hr.elim (fun u => u e.1) (fun u => u e.2)
  rw [D,P,UV.OpticalPairVolume.transitionDensity,piecewise_eq_of_notMem _ _ _ h]
  exact ENNReal.zero_div

end UV.AxialBridge
