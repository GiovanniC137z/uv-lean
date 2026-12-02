import UV.FourierLockingDistribution

/-! The Fourier-locking test identity as an equality of continuous linear
functionals on the full ambient Schwartz space.  Both delta distributions
are constructed as restrictions followed by actual Lebesgue integrals. -/

noncomputable section
open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace UV

def lockingZeroSum (n : ℕ) : LockingTail n →L[ℝ] LockingSpace n :=
  (lockingShear n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (LockingTail n))

@[simp] theorem lockingZeroSum_apply (n : ℕ) (y : LockingTail n) :
    lockingZeroSum n y = WithLp.toLp 2 (Fin.cons (-∑ i, y i) y) := by
  simp [lockingZeroSum]

theorem lockingZeroSum_antilipschitz (n : ℕ) :
    AntilipschitzWith ((lockingShear n).antilipschitz.k * 1) (lockingZeroSum n) := by
  have hi : AntilipschitzWith 1 (ContinuousLinearMap.inr ℝ ℝ (LockingTail n)) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simp [dist_eq_norm, Prod.norm_def]
  simpa only [one_mul, mul_one] using (lockingShear n).antilipschitz.comp hi

def coordinateDiagonalDelta (n : ℕ) : 𝓢(LockingSpace n, ℂ) →L[ℂ] ℂ :=
  (SchwartzMap.integralCLM ℂ (volume : Measure ℝ)).comp
    (SchwartzMap.compCLMOfAntilipschitz ℂ (lockingDiagonal n).hasTemperateGrowth
      (lockingDiagonal_antilipschitz n))

def coordinateSumDelta (n : ℕ) : 𝓢(LockingSpace n, ℂ) →L[ℂ] ℂ :=
  (SchwartzMap.integralCLM ℂ (volume : Measure (LockingTail n))).comp
    (SchwartzMap.compCLMOfAntilipschitz ℂ (lockingZeroSum n).hasTemperateGrowth
      (lockingZeroSum_antilipschitz n))

@[simp] theorem coordinateDiagonalDelta_apply (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) :
    coordinateDiagonalDelta n φ = ∫ t : ℝ, φ (lockingDiagonal n t) := rfl

@[simp] theorem coordinateSumDelta_apply (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) :
    coordinateSumDelta n φ = ∫ y : LockingTail n,
      φ (WithLp.toLp 2 (Fin.cons (-∑ i, y i) y)) := by
  simp [coordinateSumDelta]

def bareFourierDilation (n : ℕ) : LockingSpace n ≃L[ℝ] LockingSpace n :=
  (LinearEquiv.smulOfNeZero ℝ (LockingSpace n) (2 * Real.pi)⁻¹
    (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))).toContinuousLinearEquiv

@[simp] theorem bareFourierDilation_apply (n : ℕ) (v : LockingSpace n) :
    bareFourierDilation n v = (2 * Real.pi)⁻¹ • v := rfl

def bareFourierSchwartz (n : ℕ) :
    𝓢(LockingSpace n, ℂ) →L[ℂ] 𝓢(LockingSpace n, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (bareFourierDilation n)).comp
    (SchwartzMap.fourierTransformCLM ℂ)

theorem bareFourierSchwartz_apply (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) (v : LockingSpace n) :
    bareFourierSchwartz n φ v = bareFourierTransform n φ v := by
  change Real.fourierIntegral φ (bareFourierDilation n v) = bareFourierTransform n φ v
  rw [bareFourierDilation_apply, Real.fourierIntegral_eq', bareFourierTransform]
  apply integral_congr_ae
  filter_upwards with κ
  simp only [inner_smul_right, smul_eq_mul]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The exact displayed Fourier identity as equality of actual tempered
distributions, for arbitrary positive ambient dimension K=n+1. -/
theorem fourier_locking_tempered_identity (n : ℕ) :
    (coordinateDiagonalDelta n).comp (bareFourierSchwartz n) =
      (2 * Real.pi) • coordinateSumDelta n := by
  ext φ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    coordinateDiagonalDelta_apply, coordinateSumDelta_apply]
  simp_rw [bareFourierSchwartz_apply]
  exact fourier_locking_distribution n φ

theorem normalized_diagonal_measure_factor (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) :
    (∫ s : ℝ, φ (lockingDiagonal n (s / Real.sqrt (n + 1)))) =
      Real.sqrt (n + 1) • coordinateDiagonalDelta n φ := by
  rw [Measure.integral_comp_div (fun t => φ (lockingDiagonal n t)) (Real.sqrt (n + 1)),
    coordinateDiagonalDelta_apply,
    abs_of_nonneg (Real.sqrt_nonneg _)]

end UV
