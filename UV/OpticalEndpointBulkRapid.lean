import UV.OpticalEndpointBulkCycles

/-! Every order of the manuscript's normal endpoint decay. The seminorms depend on the fixed packet and the derivative order, never on depth or momenta. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open UV.OpticalBulk
open scoped FourierTransform SchwartzMap
namespace NormalPacket
variable (H : NormalPacket)

theorem rapid (n : ℕ) : ∃ C : ℝ,0≤C ∧ ∀ u : ℝ,0≤u→
    (1+u)^n*|sineIntegral H.h u|≤C := by
  let F:=SchwartzMap.fourierTransformCLE ℂ H.oddSchwartz
  let D:=(SchwartzMap.seminorm ℝ 0 0) F+(SchwartzMap.seminorm ℝ n 0) F
  have d : 0≤D:=add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  refine ⟨(1+2*π)^n*D,by positivity,?_⟩
  intro u hu
  let x:=u/(2*π)
  have a : 0≤x:=by unfold x; positivity
  have b : 2*π*x=u:=mul_div_cancel₀ u (by positivity)
  have t : |sineIntegral H.h u|≤‖F x‖ := by
    change _ ≤ ‖𝓕 H.oddSchwartz x‖
    rw [H.cycles,b,norm_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith [abs_nonneg (sineIntegral H.h u)]
  have w : max 1 x ^ n * ‖F x‖ ≤ D := by
    rcases le_total x 1 with h|h
    · rw [max_eq_left h,one_pow,one_mul]
      exact (SchwartzMap.norm_le_seminorm ℝ F x).trans (le_add_of_nonneg_right (apply_nonneg _ _))
    · rw [max_eq_right h]
      have l:=SchwartzMap.norm_pow_mul_le_seminorm ℝ F n x
      rw [Real.norm_eq_abs,abs_of_nonneg a] at l
      exact l.trans (le_add_of_nonneg_left (apply_nonneg _ _))
  have v : 1+u≤(1+2*π)*max 1 x := by
    rw [add_mul,one_mul]
    exact add_le_add (le_max_left _ _) (b.ge.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) v n) t (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left w (by positivity)

theorem rapid_endpoint (n : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ {a : ℝ},0<a→∀ (P η : ℝ),0≤η→
      sineEndpoint H.h a P η ≤ C*a^((3:ℝ)/2)*exp (-a*P)*(1+a*η)^(-(n:ℤ)) := by
  obtain ⟨C,h,k⟩:=H.rapid n
  refine ⟨sqrt (2/π)*C,by positivity,?_⟩
  intro a ha P η hη
  have r : a^((3:ℝ)/2)=a*sqrt a := by
    rw [show (3:ℝ)/2=1+1/2 by norm_num,rpow_add ha,rpow_one,sqrt_eq_rpow]
  rw [sineEndpoint,sineReadout_scaling H.left ha,r,zpow_neg,zpow_natCast,
    abs_mul,abs_of_pos (by positivity : 0<a*exp (-a*P)),abs_mul,
    abs_of_nonneg (by positivity : 0≤sqrt (2/π)*sqrt a),←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (sqrt (2/π)*(a*sqrt a)*exp (-a*P))*((1+a*η)^n*|sineIntegral H.h (a*η)|) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (k _ (mul_nonneg ha.le hη))
      (by positivity : 0≤sqrt (2/π)*(a*sqrt a)*exp (-a*P))).trans_eq (by ring)

end NormalPacket

end UV.OpticalMoment
