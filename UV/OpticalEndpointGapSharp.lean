import UV.OpticalEndpointGapGrid

/-! Choose the exponential tilt separately at each moment order. This gives factorial growth for the squared standardized increment, strong enough for an exponential estimate of the path minimum. -/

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

open private UV.OpticalPairVolume.exponential_bound from UV.SwitchedFinishIncrement
open private UV.OpticalPairVolume.Z from UV.NeutralTipHeatIncrement

theorem factorial_tilt {m:ℕ} (hm:0<m) {x:ℝ} (hx:0≤x) :
    (x^2/(m:ℝ))^m≤exp (2*x)*(m.factorial:ℝ) := by
  have p:0<(m:ℝ):=by exact_mod_cast hm
  have e:=pow_div_factorial_le_exp x hx m
  rw [div_le_iff₀ (by positivity)] at e
  have a:=pow_le_pow_left₀ (div_nonneg hx p.le)
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (x/m))) m
  rw [←exp_nat_mul,mul_div_cancel₀ _ p.ne'] at a
  rw [sq,mul_div_assoc,mul_pow,two_mul,exp_add,mul_right_comm]
  exact mul_le_mul e a (by positivity) (by positivity)

theorem gaussian_ratio {T:ℝ} (hT:0<T) :
    ∃ C:ℝ,0≤C ∧ ∀ m:ℕ,0<m → ∀ s∈Icc 0 T,∀ t∈Icc 0 T,s<t →
      (∫ p,radialRatio s t p^m ∂neutralContinuousRadialLaw hT)
       ≤ C*(exp 36)^m*(m.factorial:ℝ) := by
  letI := neutral_continuous_radial_probability hT
  let B:=2*∫ r,neutralEigenfunction neutralFrequency r^2 ∂radialMeasure
  have nb : 0≤B := mul_nonneg zero_le_two (integral_nonneg fun _=>sq_nonneg _)
  let E:=neutralFrequency^2
  let C:=exp (T*E)/UV.OpticalPairVolume.Z*(2*B)
  refine ⟨C,by unfold C UV.OpticalPairVolume.Z;positivity,?_⟩
  intro m hm s hs t ht lt
  have r:0<(m:ℝ):=by exact_mod_cast hm
  have u:=sub_pos.mpr lt
  let a:=sqrt ((m:ℝ)/(t-s))
  have ha:0<a:=by unfold a;positivity
  have a2:a^2=(m:ℝ)/(t-s):=sq_sqrt (by positivity)
  let f:=fun p:RadialHistory T=>exp (2*a*|p.val t-p.val s|)
  have i : Integrable f (neutralContinuousRadialLaw hT) := by
    apply Integrable.of_bound (C:=exp (2*a)) (by unfold f;fun_prop)
    filter_upwards [neutral_continuous_radial_wall hT] with p wall
    unfold f
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    apply mul_le_of_le_one_right (by positivity)
    rw [abs_le]
    constructor <;> linarith [wall _ hs,wall _ ht,p.property _ hs,p.property _ ht]
  obtain ⟨_,_,h⟩:=neutral_increment_moments hT m
  refine (integral_mono (h s hs t ht).1 (i.mul_const (m.factorial:ℝ)) ?_).trans ?_
  · intro p
    have d:=factorial_tilt hm (show 0≤a*|p.val t-p.val s| by positivity)
    rw [mul_pow,sq_abs,a2,←mul_assoc 2] at d
    rw [show (m:ℝ)/(t-s)*(p.val t-p.val s)^2/(m:ℝ)=radialRatio s t p by
          rw [radialRatio,abs_of_pos u];field_simp] at d
    exact d
  · rw [integral_mul_const]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have b := UV.OpticalPairVolume.exponential_bound hT hs ht lt (show 0<2*a by positivity)
    rw [show (t-s)*(9*(2*a)^2)=(m:ℝ)*36 by rw [mul_pow,a2];field_simp;ring,exp_nat_mul] at b
    apply b.trans
    unfold C
    rw [show exp (T*E)/UV.OpticalPairVolume.Z*(2*B)*exp 36^m=
        exp (T*E)/UV.OpticalPairVolume.Z*(2*(exp 36^m*B)) by ring]
    apply mul_le_mul_of_nonneg_right _ (by change 0≤2*(exp 36^m*B);positivity)
    apply div_le_div_of_nonneg_right _ (by unfold UV.OpticalPairVolume.Z;positivity)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((sub_le_self _ hs.1).trans ht.2) (sq_nonneg _))

end Gap

end UV.OpticalMoment
