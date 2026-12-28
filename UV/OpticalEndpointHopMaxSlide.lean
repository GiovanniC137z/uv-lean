import UV.OpticalEndpointHopGround

/-! A Fourier difference identity with both moving endpoints. Only ordinary interval integrals and translation of the carrier coordinate enter. -/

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
namespace Window
open Gap

open UV
def diff (f:ℝ→ℂ) (h t:ℝ) := f t-f (t+h)

theorem slide {f:ℝ→ℂ} (c:Continuous f) (ν h t:ℝ) :
    (1-openingFourierWave ν h)*intervalAmplitude 0 t f ν =
      (intervalAmplitude 0 h f ν-intervalAmplitude t (t+h) f ν) -
        openingFourierWave ν h*intervalAmplitude 0 t (diff f h) ν := by
  let z (s:ℝ):=f s*openingFourierWave ν s
  let b (s:ℝ):=f (s+h)*openingFourierWave ν s
  have cz : Continuous z:=c.mul (opening_fourier_wave_continuous ν)
  have cb : Continuous b:=(c.comp (continuous_id.add continuous_const)).mul
    (opening_fourier_wave_continuous ν)
  have a : intervalAmplitude 0 t (diff f h) ν =
      intervalAmplitude 0 t f ν-∫ s in (0:ℝ)..t,b s := by
    rw [intervalAmplitude,intervalAmplitude,←intervalIntegral.integral_sub
      (cz.intervalIntegrable _ _) (cb.intervalIntegrable _ _)]
    simp only [diff,b,z,sub_mul]
  have e : openingFourierWave ν h*(∫ s in (0:ℝ)..t,b s)=intervalAmplitude h (t+h) f ν := by
    rw [←intervalIntegral.integral_const_mul]
    have eq : (fun s=>openingFourierWave ν h*b s)=fun s=>z (s+h) := by
      funext s
      simp only [z,b,openingFourierWave,Complex.ofReal_add]
      rw [←mul_assoc,mul_comm _ (f _),mul_assoc,←Complex.exp_add]
      congr 2
      ring
    rw [eq,intervalIntegral.integral_comp_add_right,zero_add];rfl
  have d : intervalAmplitude 0 h f ν + intervalAmplitude h (t+h) f ν =
      intervalAmplitude 0 t f ν + intervalAmplitude t (t+h) f ν :=
    (intervalIntegral.integral_add_adjacent_intervals (cz.intervalIntegrable _ _)
      (cz.intervalIntegrable _ _)).trans (intervalIntegral.integral_add_adjacent_intervals
        (cz.intervalIntegrable _ _) (cz.intervalIntegrable _ _)).symm
  rw [a,mul_sub (openingFourierWave ν h),e]
  linear_combination -d

theorem uniform_length {f:ℝ→ℂ} {B:ℝ} (b:∀ s,‖f s‖≤B) (ν a t:ℝ) :
    ‖intervalAmplitude a t f ν‖≤B*|t-a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x _
  rw [norm_mul,opening_fourier_wave_norm,mul_one]
  exact b x

theorem slide_bound {f:ℝ→ℂ} (c:Continuous f) {B:ℝ} (b:∀ s,‖f s‖≤B)
    (ν t:ℝ) {h:ℝ} (hh:0<h) :
    ‖1-openingFourierWave ν h‖*‖intervalAmplitude 0 t f ν‖≤
      2*B*h+‖intervalAmplitude 0 t (diff f h) ν‖ := by
  rw [←norm_mul,slide c]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le _ _).trans ((add_le_add (uniform_length b ν 0 h)
      (uniform_length b ν t (t+h))).trans_eq ?_)
    rw [sub_zero,add_sub_cancel_left,abs_of_pos hh]
    ring
  rw [norm_mul,opening_fourier_wave_norm,one_mul]

theorem point_near {f:ℝ→ℂ} (c:Continuous f) {B:ℝ} (b:∀ s,‖f s‖≤B)
    (ν x t:ℝ) : ‖intervalAmplitude 0 t f ν‖≤
      ‖intervalAmplitude 0 x f ν‖+B*|t-x| := by
  have m := c.mul (opening_fourier_wave_continuous ν)
  have e : intervalAmplitude 0 x f ν + intervalAmplitude x t f ν =
      intervalAmplitude 0 t f ν :=
    intervalIntegral.integral_add_adjacent_intervals (m.intervalIntegrable _ _)
      (m.intervalIntegrable _ _)
  rw [←e]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (uniform_length b ν _ _))

end Window

end Hopping

end UV.OpticalMoment
