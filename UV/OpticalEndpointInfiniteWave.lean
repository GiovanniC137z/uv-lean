import UV.OpticalEndpointInfiniteStrip
import UV.ResumeStableRemainder

/-! The exact time-depth wave and the low transverse gain. A small frequency sees the first-order difference. A large frequency uses the uniform bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

def measured (a k t ν : ℝ) : ℂ :=
  (exp (-(a*k)):ℂ)*UV.openingFourierWave ν t

theorem measured_norm (a k t ν : ℝ) :
    ‖measured a k t ν‖=exp (-(a*k)) := by
  rw [measured,norm_mul,UV.opening_fourier_wave_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (exp_nonneg _)]

theorem measured_ne (a k t ν : ℝ) : measured a k t ν≠0 :=
  norm_ne_zero_iff.mp ((measured_norm _ _ _ _).symm ▸ (exp_pos (-(a*k)))).ne'

theorem measured_sub {a k t : ℝ} (ha : 0≤a) (hk : 0≤k) (ht : 0≤t) (ν : ℝ) :
    ‖measured a k t ν-1‖≤a*k+|ν| * t := by
  rw [measured,UV.openingFourierWave,Complex.ofReal_exp,←Complex.exp_add]
  refine (exp_sub_one_norm_le_of_re_nonpos ?_).trans ((norm_add_le _ _).trans_eq ?_)
  · simp [Complex.mul_re,Complex.mul_im,mul_nonneg ha hk]
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (mul_nonneg ha hk),
      norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_of_nonneg ht]

theorem soft_k {k : ℝ} (a : k≤1) (ν : ℝ) : k ≤ gain false k ν := by
  have z : k ≤ √(ν^2+k^2) := le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  unfold gain;split
  · exact a
  · exact le_min a z

theorem small_difference {a k t : ℝ} (ha : 0≤a) (hk : 0≤k) (ht : 0≤t)
    (b : k≤1) (ν : ℝ) :
    ‖measured a k t ν-1‖≤(2+a+t)*gain false k ν := by
  rw [gain,if_neg (by simp [b.not_gt])]
  by_cases l : 1≤√(ν^2+k^2)
  · rw [min_eq_left l,mul_one]
    have e : ‖measured a k t ν‖≤1 := by
      rw [measured_norm]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hk))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  rw [min_eq_right (le_of_not_ge l)]
  have x : |ν|≤√(ν^2+k^2) := le_sqrt_of_sq_le (by rw [sq_abs];exact le_add_of_nonneg_right (sq_nonneg _))
  have y : k≤√(ν^2+k^2) := le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  refine (measured_sub ha hk ht ν).trans ?_
  nlinarith [sqrt_nonneg (ν^2+k^2)]

end ContinuousLoop

end UV.OpticalMoment
