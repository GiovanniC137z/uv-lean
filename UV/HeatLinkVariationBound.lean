import UV.HeatLinkVariationSmooth
import UV.ZeroKuboLogBound

/-! The exact curvature estimate for an arbitrary smooth real line, before specializing to Maxwell test directions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {hr : 0 < R} {b : Frame}
variable {B : Connection (frame hr)} {U : ℝ} (F : Connection (frame hr))
  (e : ℝ) (ha : 0 < a) (hR : 1 ≤ R) (hm : 0 < m)

theorem dilation_control (h : Controlled B U) (t : ℝ) :
    Controlled (dilation B t) (t^2*U) := by
  have f (x : V) : ‖(dilation B t).A x‖^2 = t^2 * ‖B.A x‖^2 := by
    simp only [dilation,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have g (x d : V) : ‖diff (dilation B t).A x d‖^2 = t^2 * ‖diff B.A x d‖^2 := by
    simp only [diff,dilation,←smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  refine ⟨mul_nonneg (sq_nonneg t) h.nonneg,?_,fun d => ?_⟩
  · simp_rw [f,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h.base (sq_nonneg t)).trans_eq (by ring)
  simp_rw [g,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h.move d) (sq_nonneg t)).trans_eq (by ring)

include hR

theorem difference_bound (h : Controlled B U) (t : ℝ) :
    |difference F B e ha m t| ≤ fullConstant a hm * e^2 * U * t^2 := by
  have h₁ (x : V) : (shift F B t).A x=(shift F B 0).A x+(dilation B t).A x := by
    simp only [shift,dilation,zero_smul,add_zero]
  have h₂ (x : V) : (shift F B (-t)).A x=(shift F B 0).A x-(dilation B t).A x := by
    simp only [shift,dilation,neg_smul,zero_smul,add_zero,sub_eq_add_neg]
  exact (exact_second_difference hR ha hm h₁ h₂ (dilation_control h t) e).trans_eq (by ring)

theorem hessian_bound (h : Controlled B U) :
    |second F B e ha m| ≤ fullConstant a hm * e^2 * U := by
  refine le_of_tendsto (ratio F B e ha).abs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have z := sq_pos_of_ne_zero (show t ≠ 0 from ht)
  rw [abs_div,abs_of_pos z,div_le_iff₀ z]
  exact difference_bound F e ha hR hm h t


end UV.HeatBulk.Variation
