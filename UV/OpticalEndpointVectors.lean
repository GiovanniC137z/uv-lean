import UV.OpticalEndpointEndpoints

/-! The ground-state change of density is exact for every radial L² vector, even unbounded vectors and either singular endpoint. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight from UV.NeutralTipGroundKernel

def ratio (v : RadialL2) (r : ℝ) := ‖v r‖/|unitWave r|

theorem wave_pos {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) : 0<unitWave r :=
  mul_pos (sq_pos_of_pos hr.1) (neutral_profile_normalized.2.1 _ hr)

theorem scaled_square (v : RadialL2) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    unitWave r^2*ratio v r^2=‖v r‖^2 := by
  rw [ratio,div_pow,sq_abs,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 (wave_pos hr).ne')]

def endpoint (v : RadialL2) : Boundary where
  f := ratio v
  nn r := div_nonneg (norm_nonneg _) (abs_nonneg _)
  m := (Lp.stronglyMeasurable v).measurable.norm.div wave_m.abs
  sq := by
    unfold law
    rw [UV.OpticalPairVolume.prepared_weight_measure,integrable_withDensity_iff_integrable_smul'
      UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _=>ENNReal.ofReal_lt_top)]
    have i := (memLp_two_iff_integrable_sq_norm
      (Lp.stronglyMeasurable v).aestronglyMeasurable).mp (Lp.memLp _)
    apply i.congr
    filter_upwards [radial_in] with r hr
    change ‖v r‖^2=(ENNReal.ofReal (r^4*neutralProfile r^2)).toReal*ratio v r^2
    rw [ENNReal.toReal_ofReal (by positivity),←scaled_square v hr,unitWave]
    ring

theorem endpoint_norm (v : RadialL2) : size (endpoint v) = ‖v‖ := by
  have h : (∫ r,(endpoint v).f r^2 ∂law)=‖v‖^2 := by
    rw [wave_integral,←half_norm]
    exact integral_congr_ae (radial_in.mono fun _ hr => scaled_square v hr)
  rw [size,h,sqrt_sq (norm_nonneg _)]

def markedPath (P : Cost) {T : ℝ} (v w : RadialL2) (p : RadialHistory T) :=
  ratio v (p.val 0)*exp (neutralRadialOccupation P.V p)*ratio w (p.val T)

theorem positive_moment (P : Cost) {T : ℝ} (ht : 0<T) :
    ∃ C>0,∀ v w : RadialL2,
      Integrable (markedPath P v w) (neutralContinuousRadialLaw ht) ∧
      (∫ p,markedPath P v w p ∂neutralContinuousRadialLaw ht) ≤ ‖v‖*(C*‖w‖) := by
  obtain ⟨C,c,b⟩ := all_endpoints P ht
  refine ⟨C,c,fun v w=>?_⟩
  have i : Integrable (markedPath P v w) (neutralContinuousRadialLaw ht) :=
    boundary_finite P ht (endpoint v) (endpoint w)
  have a := b (endpoint v) (endpoint w)
  rw [endpoint_norm,endpoint_norm] at a
  refine ⟨i,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤‖v‖*(C*‖w‖))).mp
  rw [ofReal_integral_eq_lintegral_ofReal i (.of_forall fun p=>
    mul_nonneg (mul_nonneg ((endpoint v).nn _) (exp_nonneg _)) ((endpoint w).nn _))]
  exact a

end UV.OpticalMoment
