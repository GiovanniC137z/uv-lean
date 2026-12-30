import UV.BallLineChord
import UV.BallLinePeak
import Mathlib.Analysis.Real.Pi.Bounds
import UV.RestShellKinematics

noncomputable section
namespace UV.RestShell
open Set Metric Real MeasureTheory Filter
open scoped Topology


theorem amplitude (n : ℕ) {a : ℝ} (ha : 0<a) :
    |(normalShellCharacteristic (EuclideanSpace.single (0:Fin (n+1+1)) a)).re|^2 ≤
      (2/a)^2*((((n+1:ℕ):ℝ)/2+1)/π) := by
  rw [normal_shell_axis_cosine]
  unfold wilsonBallMeasure ProbabilityTheory.cond
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (volume (ball (0:NormalBall (n+1+1)) 1)).toReal⁻¹)]
  let V := (volume.real (ball (0:NormalBall (n+1+1)) 1))⁻¹
  have he := mul_le_mul_of_nonneg_left (section_bound (n+1) ha) (show 0≤V by unfold V;positivity)
  rw [Real.norm_eq_abs,mul_left_comm V (2/a)] at he
  apply (pow_le_pow_left₀ (mul_nonneg (show 0≤V by unfold V;positivity) (abs_nonneg _)) he 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (volume_ratio n) (sq_nonneg _)

theorem charged_high {L m τ : ℝ} (h : L*m=1) (ht : 16≤τ) :
    |chargedFactor L m τ|^2 ≤ 249/(2*π*τ*(τ-1)) ∧ 249/(2*π*τ*(τ-1)) < 43/τ^2 := by
  have hp : 0<τ := by linarith
  have hm : 0<τ-1 := by linarith
  have hy : 0<τ*(τ-1) := by positivity
  constructor
  · unfold chargedFactor DiracTransfer.ballMark
    rw [mul_assoc 2 L m,h,mul_one]
    apply (amplitude 246 (show 0<2*√(τ*(τ-1)) by positivity)).trans_eq
    rw [div_pow,mul_pow,sq_sqrt hy.le]
    push_cast
    field_simp
    ring
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hq := mul_lt_mul_of_pos_right pi_gt_d2 hm
    have hh : 249*τ<86*(π*(τ-1)) := by linarith
    nlinarith only [mul_lt_mul_of_pos_right hh hp]

end UV.RestShell
