import UV.OpticalEndpointCircleConnected

/-! Return to the manuscript’s weighted radial coordinate r⁴ dr and normalized Haar angle. The change to stationary endpoints preserves the entire L² norm. -/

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
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.preparedWeight
  from UV.NeutralTipGroundKernel

def quarticBase := radialMeasure.withDensity (fun r : ℝ=>ENNReal.ofReal (r^4))
abbrev normalVolume := quarticBase.prod haar
abbrev NormalVector := Lp ℂ 2 normalVolume
def squareProfile (q : Polar) := ENNReal.ofReal (neutralProfile q.1^2)
theorem profile_m : Measurable squareProfile :=
  ((neutral_profile_normalized.1.comp measurable_fst).pow_const 2).ennreal_ofReal

theorem volume_change : stationary=normalVolume.withDensity squareProfile := by
  have e : UV.OpticalMoment.law=quarticBase.withDensity
      (fun r=>ENNReal.ofReal (neutralProfile r^2)) := by
    unfold UV.OpticalMoment.law quarticBase
    rw [UV.OpticalPairVolume.prepared_weight_measure,
      ←withDensity_mul _ (f:=fun r : ℝ=> ENNReal.ofReal (r^4)) (measurable_id.pow_const (4:ℕ)).ennreal_ofReal
        (neutral_profile_normalized.1.pow_const (2:ℕ)).ennreal_ofReal]
    congr 1
    funext r
    simp only [UV.OpticalPairVolume.preparedWeight,Pi.mul_apply,ENNReal.ofReal_mul (by positivity : 0≤r^4)]
  unfold stationary
  rw [e,prod_withDensity_left (neutral_profile_normalized.1.pow_const (2:ℕ)).ennreal_ofReal]
  rfl

theorem profile_pos : ∀ᵐ a ∂normalVolume, 0<neutralProfile a.1 := by
  have h : ∀ᵐ r ∂quarticBase,r∈Ioo (0:ℝ) 1 := (withDensity_absolutelyContinuous _ _).ae_le radial_in
  exact Measure.quasiMeasurePreserving_fst.ae
    (h.mono fun r hr=>neutral_profile_normalized.2.1 r hr)

def readNormal (v : NormalVector) (a : Polar) := v a / (neutralProfile a.1:ℂ)

theorem readNormal_m (v : NormalVector) : Measurable (readNormal v) :=
  (Lp.stronglyMeasurable v).measurable.div
    (Complex.measurable_ofReal.comp (neutral_profile_normalized.1.comp measurable_fst))

theorem normal_cost (v : NormalVector) :
    (fun a=>(squareProfile a).toReal • ‖readNormal v a‖^2) =ᵐ[normalVolume] (fun a=>‖v a‖^2) := by
  filter_upwards [profile_pos] with a h
  rw [squareProfile,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,readNormal,norm_div,
    Complex.norm_real,Real.norm_of_nonneg h.le,div_pow,←mul_div_assoc,mul_div_cancel_left₀ _
      (pow_ne_zero _ h.ne')]

theorem normal_mem (v : NormalVector) : MemLp (readNormal v) 2 stationary := by
  rw [memLp_two_iff_integrable_sq_norm (readNormal_m v).aestronglyMeasurable,
    volume_change,integrable_withDensity_iff_integrable_smul' profile_m
    (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  exact (Lp.memLp v).norm.integrable_sq.congr (normal_cost v).symm

def toStationary (v : NormalVector) : State := (normal_mem v).toLp _
theorem normal_read (v : NormalVector) :
    (toStationary v:Polar→ℂ) =ᵐ[stationary] readNormal v := (normal_mem v).coeFn_toLp

theorem normal_norm (v : NormalVector) : ‖toStationary v‖=‖v‖ := by
  have e := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) v v)
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) v v)] at e
  simp only [←norm_sq_eq_re_inner] at e
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←state_sq,e,integral_congr_ae ((normal_read v).mono fun _ h=>congrArg
    (fun z : ℂ=>‖z‖^2) h),volume_change,integral_withDensity_eq_integral_toReal_smul
    profile_m (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (normal_cost v)

end Model

end UV.OpticalMoment
