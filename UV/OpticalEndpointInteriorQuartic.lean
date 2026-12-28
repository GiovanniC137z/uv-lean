import UV.OpticalEndpointCircleCoordinates
import UV.OpticalEndpointNormalization

/-! Multiplication by the square of the radius embeds every endpoint in the manuscript's weighted radial space isometrically into the heat representation. -/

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


abbrev RadialEnd := Lp ℂ 2 quarticBase

def radialScale (v : RadialEnd) (r : ℝ) := ((r^2:ℝ):ℂ)*v r

theorem radial_scale_m (v : RadialEnd) : Measurable (radialScale v) :=
  (Complex.measurable_ofReal.comp (measurable_id.pow_const (2:ℕ))).mul
    (Lp.stronglyMeasurable v).measurable

theorem radial_scale_eq (v : RadialEnd) (r : ℝ) :
    (ENNReal.ofReal (r^4)).toReal • ‖v r‖^2=‖radialScale v r‖^2 := by
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,radialScale,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  ring

theorem quartic_m : Measurable (fun r:ℝ=>ENNReal.ofReal (r^4)) :=
  (measurable_id.pow_const (4:ℕ)).ennreal_ofReal

theorem radial_scale_mem (v : RadialEnd) : MemLp (radialScale v) 2 radialMeasure := by
  have i : Integrable (fun r => ‖v r‖^2) quarticBase := (Lp.memLp v).norm.integrable_sq
  erw [integrable_withDensity_iff_integrable_smul' (μ:=radialMeasure) quartic_m
    (.of_forall fun _=>ENNReal.ofReal_lt_top)] at i
  rw [memLp_two_iff_integrable_sq_norm (radial_scale_m v).aestronglyMeasurable]
  exact i.congr (ae_of_all _ (radial_scale_eq v))

def scaledEnd (v : RadialEnd) : RadialL2 := (radial_scale_mem v).toLp _

theorem scaled_end_read (v : RadialEnd) :
    (scaledEnd v:ℝ→ℂ) =ᵐ[radialMeasure] radialScale v := (radial_scale_mem v).coeFn_toLp

theorem scaled_end_norm (v : RadialEnd) : ‖scaledEnd v‖=‖v‖ := by
  have e := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) v v)
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) v v)] at e
  simp only [←norm_sq_eq_re_inner] at e
  change ‖v‖^2=∫ r,‖v r‖^2 ∂quarticBase at e
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←half_norm,e,integral_congr_ae ((scaled_end_read v).mono fun _ h=>congrArg
    (fun z : ℂ=>‖z‖^2) h)]
  erw [integral_withDensity_eq_integral_toReal_smul (μ:=radialMeasure)
    quartic_m (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun r=>(radial_scale_eq v r).symm)

theorem scaled_ne {v : RadialEnd} (hv : v≠0) : scaledEnd v≠0 :=
  norm_ne_zero_iff.mp ((scaled_end_norm v).trans_ne (norm_ne_zero_iff.mpr hv))

end Model

end UV.OpticalMoment
