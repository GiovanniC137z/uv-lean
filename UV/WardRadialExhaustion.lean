import UV.CliffordContact
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Asymptotics.Defs

/-! An explicit integrated remainder for the original soft-Ward bubble.
The estimate includes the locally integrable zero-kernel-mass endpoint. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Interval

namespace UV

def wardRadialError (a M m e r : ℝ) : ℝ :=
  r ^ 3 * (wardTrace a M m e (r ^ 2) + 4 * e^2 * a^2)

def wardRadialErrorEnvelope (a M e r : ℝ) : ℝ :=
  e^2 * ((16 + 4*a^2*M^2) * r + 8*a*r^2)

theorem wardRadialError_bound {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (M m e : ℝ) :
    |wardRadialError a M m e r| ≤ wardRadialErrorEnvelope a M e r := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hm : 0 < r^2 + m^2 := by positivity
  have hM : 0 < r^2 + M^2 := by positivity
  have hs : 0 < Real.sqrt (r^2 + M^2) := Real.sqrt_pos.mpr hM
  have hrs : r ≤ Real.sqrt (r^2 + M^2) := by
    exact (Real.le_sqrt hr.le (by positivity)).mpr (by nlinarith [sq_nonneg M])
  let A := 8 * (r^2 + 2*m^2) / (r^2 + m^2)^2
  let B := 8*a*r^2 / (Real.sqrt (r^2 + M^2)*(r^2 + m^2))
  let C := 4*a^2*M^2 / (r^2 + M^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he : wardRadialError a M m e r = r^3 * e^2 * (A - B + C) := by
    unfold wardRadialError wardTrace A B C
    field_simp
    ring
  have habs : |A - B + C| ≤ A + B + C := by
    calc
      _ ≤ |A - B| + |C| := abs_add_le _ _
      _ ≤ |A| + |B| + |C| := add_le_add_right (abs_sub _ _) _
      _ = _ := by rw [abs_of_nonneg hA, abs_of_nonneg hB, abs_of_nonneg hC]
  have hAb : A ≤ 16 / r^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hm) hr2).mpr
    nlinarith [sq_nonneg (r^2), sq_nonneg (m^2), mul_nonneg (sq_nonneg r) (sq_nonneg m)]
  have hBb : B ≤ 8*a/r := by
    apply (div_le_div_iff₀ (mul_pos hs hm) hr).mpr
    have hh : r^2*r ≤ Real.sqrt (r^2+M^2)*(r^2+m^2) := by
      calc
        _ ≤ r*(r^2+m^2) := by nlinarith [mul_nonneg hr.le (sq_nonneg m)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hrs hm.le
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*a by positivity)]
  have hCb : C ≤ 4*a^2*M^2/r^2 :=
    div_le_div_of_nonneg_left (by positivity) hr2 (by nlinarith [sq_nonneg M])
  rw [he, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.le 3), abs_of_nonneg (sq_nonneg e)]
  calc
    _ ≤ r^3 * e^2 * (A+B+C) := mul_le_mul_of_nonneg_left habs (by positivity)
    _ ≤ r^3 * e^2 * (16/r^2 + 8*a/r + 4*a^2*M^2/r^2) := by gcongr
    _ = wardRadialErrorEnvelope a M e r := by
      unfold wardRadialErrorEnvelope
      field_simp
      ring

theorem wardRadialError_measurable (a M m e : ℝ) : Measurable (wardRadialError a M m e) := by
  unfold wardRadialError wardTrace
  fun_prop

theorem wardRadialError_intervalIntegrable {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (M m e : ℝ) : IntervalIntegrable (wardRadialError a M m e) volume 0 R := by
  have hi : IntervalIntegrable (wardRadialErrorEnvelope a M e) volume 0 R :=
    (by unfold wardRadialErrorEnvelope; fun_prop : Continuous (wardRadialErrorEnvelope a M e)).intervalIntegrable 0 R
  apply hi.mono_fun' (wardRadialError_measurable a M m e).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le hR] at hr
  simpa only [Real.norm_eq_abs] using wardRadialError_bound ha hr.1 M m e

theorem wardRadialError_integral_bound {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (M m e : ℝ) :
    |∫ r in (0 : ℝ)..R, wardRadialError a M m e r| ≤
      e^2 * ((16+4*a^2*M^2)*R^2/2 + 8*a*R^3/3) := by
  have hi : IntervalIntegrable (wardRadialErrorEnvelope a M e) volume 0 R :=
    (by unfold wardRadialErrorEnvelope; fun_prop : Continuous (wardRadialErrorEnvelope a M e)).intervalIntegrable 0 R
  have hb := intervalIntegral.norm_integral_le_of_norm_le (f := wardRadialError a M m e) hR
    (Eventually.of_forall (fun r hr => by
      simpa only [Real.norm_eq_abs] using wardRadialError_bound ha hr.1 M m e)) hi
  have he : (∫ r in (0 : ℝ)..R, wardRadialErrorEnvelope a M e r) =
      e^2 * ((16+4*a^2*M^2)*R^2/2 + 8*a*R^3/3) := by
    have h1 : IntervalIntegrable (fun r : ℝ => (16+4*a^2*M^2)*r) volume 0 R :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 R
    have h2 : IntervalIntegrable (fun r : ℝ => 8*a*r^2) volume 0 R :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 R
    unfold wardRadialErrorEnvelope
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat, zero_pow, sub_zero]
    ring
  simpa only [Real.norm_eq_abs, he] using hb

end UV
