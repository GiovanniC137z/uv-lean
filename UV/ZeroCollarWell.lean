import UV.ZeroCollarLocal
import UV.ZeroCollarBessel

/-! A local Dirichlet wave has finite energy at any angular shift if the cell avoids the tip. Its exact cost is bounded by the constant well at the left endpoint. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {a b x : ℝ}

theorem local_cross (a b x : ℝ) (k : ℕ) (v g : ℝ → ℝ) :
    cross x v g (crop a b (sine a b k)) (crop a b (cosine a b k)) =
      crop a b (cross x v g (sine a b k) (cosine a b k)) := by
  ext r
  by_cases h : r∈Ioc a b <;> simp [cross,crop,h]

theorem local_quad (a b x : ℝ) (k : ℕ) :
    quad x (crop a b (sine a b k)) (crop a b (cosine a b k)) =
      crop a b (quad x (sine a b k) (cosine a b k)) := by
  ext r
  by_cases h : r∈Ioc a b <;> simp [quad,crop,h]

theorem local_integrable (ha : 0<a) (hab : a<b) (x : ℝ) (k : ℕ) :
    IntervalIntegrable (quad x (sine a b k) (cosine a b k)) volume a b := by
  have hw : ContinuousOn (wall x) (Icc a b) := by
    have hp (r) (hr : r∈Icc a b) : 0<r := ha.trans_le hr.1
    exact (continuousOn_const.div (continuousOn_id.pow _) (fun r h => pow_ne_zero _ (hp r h).ne')).add
      (continuousOn_const.div (continuousOn_id.pow _) (fun r h => pow_ne_zero _ (hp r h).ne'))
  exact (((cosine_cont a b k).pow 2).continuousOn.add
    (hw.mul ((sine_cont a b k).pow 2).continuousOn)).intervalIntegrable_of_Icc hab.le

theorem local_test (ha : 0<a) (hab : a<b) (hb : b≤1) (x : ℝ) (k : ℕ) :
    Trial x (crop a b (sine a b k)) (crop a b (cosine a b k)) (localMode a b k) := by
  constructor
  · rw [local_quad]
    exact crop_integrable hab (local_integrable ha hab _ _)
  intro E f U
  rw [local_cross]
  constructor
  · apply crop_integrable hab
    apply (U.cross_integrable (sine_cont a b k) (cosine_cont a b k)).mono_set
    rw [uIcc_of_le hab.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha.le hb
  rw [crop_integral ha.le hab hb,U.weak ha.le hab.le hb (sine_cont a b k) (cosine_cont a b k)
    (fun r _ => sine_deriv _ _ _ r) (sine_left _ _ _) (sine_right hab _),
    ←radial_inner U.rep (local_rep a b k)]
  have he : (fun r => U.u r*crop a b (sine a b k) r) =
      crop a b (fun r => U.u r*sine a b k r) := by
    ext r
    by_cases h : r∈Ioc a b <;> simp [crop,h]
  rw [he,crop_integral ha.le hab hb]

theorem local_estimate (hx : 0≤x) (ha : 0<a) (hab : a<b) (hb : b≤1) (k : ℕ) :
    (∫ r in (0:ℝ)..1,quad x (crop a b (sine a b k)) (crop a b (cosine a b k)) r) ≤
      waveNumber a b k^2+wall x a := by
  rw [local_quad,crop_integral ha.le hab hb]
  have hi := ((cosine_cont a b k).pow 2).intervalIntegrable a b (μ:=volume)
  have hj := (((sine_cont a b k).pow 2).intervalIntegrable a b (μ:=volume)).const_mul (wall x a)
  apply (intervalIntegral.integral_mono_on hab.le (local_integrable ha hab x k)
    (hi.add hj) (fun r hr => add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (wall_le hx ha hr.1) (sq_nonneg _)))).trans_eq
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,
    (sine_norm hab k).1,(sine_norm hab k).2,mul_one]

end UV.QuarticTrace