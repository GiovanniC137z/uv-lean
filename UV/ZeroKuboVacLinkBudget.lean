import UV.ZeroKuboVacShell

/-! Norm of a directed scalar or transverse leg before the carrier basis is chosen. The incoming spatial location is used in the scalar factor, the outgoing carrier coordinate in the transverse one. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R a : ℝ} (hr : 0<R) (ha : 0<a) (x y : Step) (z : Spatial) (k : Mode)

theorem mean_le (R : ℝ) (r : Bool) : |mean R x z k r| ≤ 1 := by
  have h (t : ℝ) : ‖along R x z k r t‖ ≤ 1 := by
    rw [along,Real.norm_eq_abs]
    exact (part_le ..).trans_eq (harmonic_unit ..)
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=1) (fun t _ => h t))

theorem beam_mark (R a : ℝ) (l : Fin 3) : |beam R a k l z| ≤ gain R a k * ‖z‖ := by
  simp only [beam,ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul,abs_mul]
  have h : 0<gain R a k := exp_pos _
  rw [abs_of_pos h]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_of_le_one_left (norm_nonneg _) (polarization_norm ..))) h.le

theorem vertical_le (R a : ℝ) (r : Bool) :
    ‖verticalSource R a x y k r‖^2 ≤
      unitMass R ^2 * |y.1-x.1| * tariff R a 2 k := by
  have hp := part_le r (harmonic R k x.2*(gain R a k/freq R k:ℝ))
  rw [norm_mul,harmonic_unit,one_mul,Complex.norm_real,Real.norm_eq_abs] at hp
  rw [verticalSource,norm_smul,Real.norm_eq_abs,abs_mul,mul_pow,mul_pow,sq_abs,gate_sq]
  have htt := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs (gain R a k/freq R k),div_pow] at htt
  rw [tariff,mul_right_comm (unitMass R ^2) |y.1-x.1|]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htt (sq_nonneg _)) (abs_nonneg _)

include hr in
theorem horizontal_le (a : ℝ) (d : Ray) :
    ‖horizontalSource hr a x y z k d‖^2 ≤
      (unitMass R ^2 * ‖z‖^2 / 2) * tariff R a 1 k := by
  have hh : |mean R x z k d.1 * beam R a k d.2 z| ≤ gain R a k * ‖z‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mean_le ..)).trans (beam_mark ..)
  have h := freq_pos hr k
  rw [horizontalSource,norm_smul,Real.norm_eq_abs,mul_assoc,abs_mul,mul_pow,mul_pow,
    sq_abs,source_sq]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh 2) (sq_nonneg _))
      (by positivity)).trans_eq ?_
  rw [tariff,pow_one];ring

end UV.SlabPhoton.Vacuum
