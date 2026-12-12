import UV.ShellTailTestResults
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The normalized transverse unit ball in dimension K−1 with K=n+2. -/
noncomputable section
namespace UV.ShellTailTest
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped Topology

abbrev BallSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

def average (n : ℕ) (L Q : ℝ) :=
  (∫ x in ball (0:BallSpace n) 1, exp (-(L^2*Q^2*(√(1-‖x‖^2))^2))) /
    volume.real (ball (0:BallSpace n) 1)

theorem average_eq (n : ℕ) (L Q : ℝ) : average n L Q = gaussian n L Q := by
  let F (r : ℝ) := exp (-(L^2*Q^2*(1-r^2)))
  let B := ball (0:BallSpace n) 1
  have hb : 0 < volume.real B := by
    unfold B
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_ne_top
  have left : (∫ x in B, exp (-(L^2*Q^2*(√(1-‖x‖^2))^2))) =
      ∫ x : BallSpace n, (Iio (1:ℝ)).indicator F ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ B
    · have h : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      rw [indicator_of_mem hx,indicator_of_mem (show ‖x‖ ∈ Iio (1:ℝ) from h),
        sq_sqrt (by nlinarith [norm_nonneg x] : 0 ≤ 1-‖x‖^2)]
    · rw [indicator_of_notMem hx,indicator_of_notMem
        (show ‖x‖ ∉ Iio (1:ℝ) from fun h => hx (mem_ball_zero_iff.mpr h))]
  have h := integral_fun_norm_addHaar (volume : Measure (BallSpace n)) ((Iio (1:ℝ)).indicator F)
  simp only [BallSpace,finrank_euclideanSpace_fin,Nat.add_sub_cancel,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,smul_eq_mul] at h
  have he : (fun r : ℝ => r^n * (Iio (1:ℝ)).indicator F r) =
      (Iio (1:ℝ)).indicator (radial n (L^2*Q^2)) := by
    ext r
    by_cases hr : r ∈ Iio (1:ℝ) <;> simp [hr,indicator,radial,F]
  rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio] at h
  unfold average gaussian
  rw [left,h]
  change ((n:ℝ)+1) * (volume.real B * _) / volume.real B = _
  field_simp

theorem full_slice (n : ℕ) {L : ℝ} (hL : 0 < L) :
    (∀ Q, average n L Q = ((n:ℝ)+1) * ∫ x in Ioo (0:ℝ) 1,
      x*(1-x^2)^(((n:ℝ)-1)/2) * exp (-(L^2*Q^2*x^2))) ∧
    Tendsto (fun Q => average n L Q / (((n:ℝ)+1)/(2*L^2*Q^2))) atTop (𝓝 1) := by
  simp_rw [average_eq]
  exact ⟨gaussian_slice n L,gaussian_ratio n hL⟩

end UV.ShellTailTest
