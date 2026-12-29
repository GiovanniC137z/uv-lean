import UV.OpticalEndpointInteriorQuartic
import UV.OpticalEndpointInteriorState

/-! Nonnegative endpoints yield the physical bilinear density exactly. The same measure is the total variation bound for unrestricted complex endpoints. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open UV.OpticalCurrentCone

def PositiveEnd (v : RadialEnd) := ∀ᵐ r ∂quarticBase, v r=(‖v r‖:ℂ)

theorem quartic_equiv : radialMeasure ≪ quarticBase := by
  apply withDensity_absolutelyContinuous' quartic_m.aemeasurable
  filter_upwards [radial_in] with r hr
  exact (ENNReal.ofReal_pos.mpr (pow_pos hr.1 _)).ne'

theorem read_end (v : RadialEnd) (t : ℝ) : ∀ᵐ p ∂M.law,
    read (scaledEnd v) (p.val t)=v (p.val t)/(neutralProfile (p.val t):ℂ) := by
  apply M.read_ae (f:=fun r=>read (scaledEnd v) r=v r/(neutralProfile r:ℂ)) _ t
  filter_upwards [scaled_end_read v,radial_in] with r hr h
  have e:=h.1.ne'
  rw [read,hr,radialScale,unitWave,Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ e))

theorem physical_external (v w : RadialEnd) :
    ∀ᵐ p ∂M.law, M.external (scaledEnd v) (scaledEnd w) 0 p=
      conj (v (p.val 0)/(neutralProfile (p.val 0):ℂ))*(exp (-(energy*M.T)):ℂ)*
        (w (p.val M.T)/(neutralProfile (p.val M.T):ℂ)) := by
  filter_upwards [M.read_end v 0,M.read_end w M.T] with p hv hw
  simp [external,angular,hv,hw]

theorem physical_positive {v : RadialEnd} (hv : PositiveEnd v) (t : ℝ) :
    ∀ᵐ p ∂M.law, read (scaledEnd v) (p.val t)=(ratio (scaledEnd v) (p.val t):ℂ) := by
  filter_upwards [M.read_end v t,M.read_ae (f:=fun r=>v r=(‖v r‖:ℂ))
    (quartic_equiv.ae_le hv) t,M.read_ae radial_in t] with p e h hp
  have d := neutral_profile_normalized.2.1 _ hp
  rw [←read_norm,e,norm_div,Complex.norm_real,Real.norm_of_nonneg d.le,
    Complex.ofReal_div,←h]

theorem physical_density {v w : RadialEnd} (hv : PositiveEnd v) (hw : PositiveEnd w) :
    ∀ᵐ p ∂M.law, M.external (scaledEnd v) (scaledEnd w) 0 p=
      ((M.ends (scaledEnd v) (scaledEnd w) p).toReal:ℂ) := by
  filter_upwards [M.physical_positive hv 0,M.physical_positive hw M.T] with p a b
  rw [ends,ENNReal.toReal_ofReal (norm_nonneg _),M.ends_read,external,a,b,Complex.conj_ofReal]
  simp only [angular,Int.cast_zero,zero_pow (by decide:2≠0),zero_mul,add_zero,Complex.ofReal_mul]
  ring

end Model

end UV.OpticalMoment
