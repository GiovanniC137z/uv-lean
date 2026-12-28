import UV.OpticalEndpointHopGround
import UV.SelectionFinishRatio
import UV.SelectionFinishWindow

/-! Identification of the charged ground vector and its bounded observation in the neutral reference measure. The centrifugal coefficient is j squared. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

open UV.SeamAngular
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight from UV.NeutralTipGroundKernel

def centrifugal (j:Gap.Sector) (r:ℝ) := (j.val:ℝ)^2/r^8

theorem centrifugal_m (j:Gap.Sector) : Measurable (centrifugal j) :=
  measurable_const.div (measurable_id.pow_const 8)

theorem centrifugal_nn (j:Gap.Sector) (r:ℝ) : 0≤centrifugal j r := by
  unfold centrifugal
  positivity

variable {j:Gap.Sector} (a:Free j)

theorem charge_scale (j:Gap.Sector) : 0<3*angularScale j := mul_pos (by norm_num) (angularScale_pos j)

structure Profile (a:Free j) where
  f : ℝ→ℝ
  m : Measurable f
  C : ℝ
  cap : ∀ r,f r∈Icc (0:ℝ) C
  fits : ∀ r∈Ioo (0:ℝ) 1,unitWave r*f r=a.u r

theorem profile_exists : Nonempty (Profile a) := by
  obtain ⟨f,m,⟨C,b⟩,e⟩:=selection_terminal_ratio (charge_scale j) (signed_mode.mp a.eigen) a.pos
  exact ⟨⟨f,m,C,b,e⟩⟩

def freeProfile (a:Free j) := Classical.choice (profile_exists a)

theorem charged_forcing :
    ∃ y:RealRadialL2,complexNeutralGreen (radialComplexLift y)=a.v ∧
      ∀ᵐ r ∂radialMeasure,radialComplexLift y r=((a.e-centrifugal j r:ℝ):ℂ)*
        complexNeutralGreen (radialComplexLift y) r := by
  obtain ⟨y,c,r⟩:=selection_charge_green (charge_scale j) (signed_mode.mp a.eigen)
  refine ⟨y,Lp.ext ?_,?_⟩
  · filter_upwards [r,a.rep] with t u v
    exact u.trans v.symm
  filter_upwards [c,r] with t h u
  have q : 3*angularScale j=|(j.val:ℝ)| := by unfold angularScale;ring
  change radialComplexLift y t=(((a.e-(3*angularScale j)^2/t^8)*a.u t:ℝ):ℂ) at h
  rw [h,q,sq_abs,show complexNeutralGreen (radialComplexLift y) t=(a.u t:ℂ) from u,
    Complex.ofReal_mul]
  rfl

variable {a} (f:Profile a)

theorem Profile.representation :
    ∀ᵐ r ∂radialMeasure,a.v r=((unitWave r*f.f r:ℝ):ℂ) := by
  filter_upwards [a.rep,radial_in] with r hr h
  rw [hr,f.fits _ h]

theorem Profile.relative_read : (Model.read a.v)=ᵐ[law] fun r=>(f.f r:ℂ) := by
  unfold law
  rw [UV.OpticalPairVolume.prepared_weight_measure]
  apply (withDensity_absolutelyContinuous _ _).ae_eq
  filter_upwards [f.representation,radial_in] with r h hr
  rw [Model.read,h,Complex.ofReal_mul,mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.mpr (wave_pos hr).ne')]

theorem Profile.marginal (H:ℝ→ℝ) :
    (∫ r,H r*f.f r ∂law)=(∫ r,H r*unitWave r*a.u r ∂radialMeasure) := by
  unfold law
  rw [UV.OpticalPairVolume.prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
    UV.OpticalPairVolume.prepared_weight_measurable (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  filter_upwards [radial_in] with r hr
  rw [←f.fits _ hr]
  change (ENNReal.ofReal (r^4*neutralProfile r^2)).toReal • (H r*f.f r)=_
  rw [smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
  unfold unitWave
  ring

end Hopping

end UV.OpticalMoment
