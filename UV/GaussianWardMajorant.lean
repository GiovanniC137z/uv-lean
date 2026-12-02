import UV.GaussianWardCoefficient
import UV.WardLinearCoefficient
import UV.QuadraticExponentialDerivatives
import UV.GeneralRadialGaussian

/-! An explicit integrable third-ray-derivative majorant for the full
Gaussian weighted Ward expression. It includes the canonical numerator. -/
noncomputable section
open MeasureTheory Set Real
open scoped Topology RealInnerProductSpace

namespace UV

theorem gaussian_norm_square_ray (t : ℝ) (k Q : DiracMomentum) (s : ℝ) :
    -t * ‖k + s • Q‖ ^ 2 =
      (-t * ‖Q‖ ^ 2) * s ^ 2 + (-2 * t * ⟪k, Q⟫) * s + (-t * ‖k‖ ^ 2) := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem gaussian_shift_third_ray_derivative (t : ℝ) (k Q : DiracMomentum) (s : ℝ) :
    iteratedDeriv 3 (fun y : ℝ => wardGaussianProfile t (‖k + y • Q‖ ^ 2)) s =
      (12 * t ^ 2 * ‖Q‖ ^ 2 * ⟪k + s • Q, Q⟫ - 8 * t ^ 3 * ⟪k + s • Q, Q⟫ ^ 3) *
        wardGaussianProfile t (‖k + s • Q‖ ^ 2) := by
  have he : (fun y : ℝ => wardGaussianProfile t (‖k + y • Q‖ ^ 2)) =
      fun y => exp ((-t * ‖Q‖ ^ 2) * y ^ 2 + (-2 * t * ⟪k, Q⟫) * y + (-t * ‖k‖ ^ 2)) := by
    funext y
    unfold wardGaussianProfile
    rw [gaussian_norm_square_ray]
  rw [he, quadratic_exponential_third_derivative, ← gaussian_norm_square_ray]
  simp only [wardGaussianProfile, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

theorem gaussian_ward_prefactor_bound {t m : ℝ} (hm : 0 < m)
    (k : DiracMomentum) (ν : Fin 4) :
    ‖4 * wardGaussianProfile t (‖k‖ ^ 2) * k ν / (‖k‖ ^ 2 + m ^ 2)‖ ≤
      (2 / m) * wardGaussianProfile t (‖k‖ ^ 2) := by
  have hg : 0 ≤ wardGaussianProfile t (‖k‖ ^ 2) := exp_nonneg _
  have hd : 0 < ‖k‖ ^ 2 + m ^ 2 := by positivity
  have hk : |k ν| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k ν
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg hg, abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  have hb : 4 * ‖k‖ ≤ (2 / m) * (‖k‖ ^ 2 + m ^ 2) := by
    have hh : 4 * ‖k‖ ≤ (2 * (‖k‖ ^ 2 + m ^ 2)) / m :=
      (le_div_iff₀ hm).mpr (by nlinarith [sq_nonneg (‖k‖ - m)])
    convert hh using 1
    ring
  have h1 := mul_le_mul_of_nonneg_left hk (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hg)
  have h2 := mul_le_mul_of_nonneg_right hb hg
  nlinarith

theorem one_add_norm_cube_bound (r : ℝ) (hr : 0 ≤ r) :
    r + 1 ≤ (r + 1) ^ 3 ∧ (r + 1) ^ 3 ≤ 4 * (1 + r ^ 3) := by
  constructor
  · have hr2 := sq_nonneg r
    have hr3 := pow_nonneg hr 3
    nlinarith
  · have hh := mul_nonneg (sq_nonneg (r - 1)) (show 0 ≤ r + 1 by linarith)
    nlinarith

def gaussianWardCubicMajorant (t m : ℝ) (k : DiracMomentum) : ℝ :=
  ((8 / m) * (12 * t ^ 2 + 8 * t ^ 3)) *
    ((1 + ‖k‖ ^ 3) * exp (-t * ‖k‖ ^ 2))

theorem gaussianWardCubicMajorant_integrable {t : ℝ} (ht : 0 < t) (m : ℝ) :
    Integrable (gaussianWardCubicMajorant t m) := by
  have h0 : Integrable (fun k : DiracMomentum => exp (-t * ‖k‖ ^ 2)) := by
    simpa only [Real.rpow_zero, one_mul] using
      general_radial_gaussian_integrable (n := 4) (by norm_num) (d := 0) (by norm_num) ht
  have h3 : Integrable (fun k : DiracMomentum => ‖k‖ ^ 3 * exp (-t * ‖k‖ ^ 2)) := by
    simpa only [Real.rpow_ofNat] using
      general_radial_gaussian_integrable (n := 4) (by norm_num) (d := 3) (by norm_num) ht
  apply ((h0.add h3).const_mul ((8 / m) * (12 * t ^ 2 + 8 * t ^ 3))).congr
  filter_upwards with k
  dsimp only [gaussianWardCubicMajorant, Pi.add_apply]
  ring

theorem gaussian_ward_third_ray_bound {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (ν : Fin 4) (k Q : DiracMomentum) (hQ : ‖Q‖ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDeriv 3 (fun y : ℝ => wardWeightedRealShift (wardGaussianProfile t) m ν k (y • Q)) s‖ ≤
      gaussianWardCubicMajorant t m k * ‖Q‖ ^ 3 := by
  have hc : ContDiffAt ℝ 3 (fun y : ℝ => wardGaussianProfile t (‖k + y • Q‖ ^ 2)) s := by
    unfold wardGaussianProfile
    have hn : ContDiff ℝ 3 (fun y : ℝ => ‖k + y • Q‖ ^ 2) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).norm_sq ℝ
    exact (Real.contDiff_exp.comp (contDiff_const.mul hn)).contDiffAt
  change ‖iteratedDeriv 3 (fun y : ℝ =>
    (4 * wardGaussianProfile t (‖k‖ ^ 2) * k ν / (‖k‖ ^ 2 + m ^ 2)) *
      wardGaussianProfile t (‖k + y • Q‖ ^ 2)) s‖ ≤ _
  rw [iteratedDeriv_const_mul hc, gaussian_shift_third_ray_derivative, norm_mul, norm_mul]
  have hr : 0 ≤ ‖k‖ := norm_nonneg k
  have hq : 0 ≤ ‖Q‖ := norm_nonneg Q
  have hdot : |⟪k + s • Q, Q⟫| ≤ (‖k‖ + 1) * ‖Q‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_right _ hq
    calc
      ‖k + s • Q‖ ≤ ‖k‖ + ‖s • Q‖ := norm_add_le _ _
      _ ≤ ‖k‖ + 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        have hh := mul_le_mul hs.2 hQ hq (by norm_num : (0 : ℝ) ≤ 1)
        linarith
  have hpoly : ‖12 * t ^ 2 * ‖Q‖ ^ 2 * ⟪k + s • Q, Q⟫ -
      8 * t ^ 3 * ⟪k + s • Q, Q⟫ ^ 3‖ ≤
      (12 * t ^ 2 * (‖k‖ + 1) + 8 * t ^ 3 * (‖k‖ + 1) ^ 3) * ‖Q‖ ^ 3 := by
    calc
      _ ≤ ‖12 * t ^ 2 * ‖Q‖ ^ 2 * ⟪k + s • Q, Q⟫‖ +
        ‖8 * t ^ 3 * ⟪k + s • Q, Q⟫ ^ 3‖ := norm_sub_le _ _
      _ ≤ _ := by
        simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg ht.le,
          abs_of_nonneg hq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
        have h1 := mul_le_mul_of_nonneg_left hdot (show 0 ≤ 12 * t ^ 2 * ‖Q‖ ^ 2 by positivity)
        have h3 := pow_le_pow_left₀ (abs_nonneg _) hdot 3
        have h2 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * t ^ 3 by positivity)
        nlinarith
  have hcoarse : (12 * t ^ 2 * (‖k‖ + 1) + 8 * t ^ 3 * (‖k‖ + 1) ^ 3) ≤
      4 * (12 * t ^ 2 + 8 * t ^ 3) * (1 + ‖k‖ ^ 3) := by
    have hb := one_add_norm_cube_bound ‖k‖ hr
    have h1 := mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ 12 * t ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ 12 * t ^ 2 + 8 * t ^ 3 by positivity)
    nlinarith
  have hE : ‖wardGaussianProfile t (‖k + s • Q‖ ^ 2)‖ ≤ 1 := by
    unfold wardGaussianProfile
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
  have hG0 : 0 ≤ wardGaussianProfile t (‖k‖ ^ 2) := exp_nonneg _
  have htotal := mul_le_mul
    (mul_le_mul (gaussian_ward_prefactor_bound hm k ν) hpoly (norm_nonneg _)
      (by positivity : 0 ≤ (2 / m) * wardGaussianProfile t (‖k‖ ^ 2))) hE
    (norm_nonneg _) (by positivity)
  rw [← mul_assoc]
  apply htotal.trans
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcoarse (pow_nonneg hq 3))
    (show 0 ≤ (2 / m) * wardGaussianProfile t (‖k‖ ^ 2) by positivity)
  convert hh using 1 <;> dsimp only [gaussianWardCubicMajorant, wardGaussianProfile] <;> ring

end UV
