import UV.SchwartzMarginal
import UV.FourierLockingCoordinates

/-! The full Fourier-locking identity, tested against every ambient Schwartz
function.  The integral over the coordinate diagonal equals exactly 2π
times the coordinate-elimination delta on the sum of momenta.  This
includes K=1 and does not replace the delta distribution by a formal
pointwise infinite integral. -/

noncomputable section
open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace UV

def lockingSchwartzShear (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) :
    𝓢(ℝ × LockingTail n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lockingShear n) φ

def lockingMomentumMarginal (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) : ℝ → ℂ :=
  schwartzMarginal (lockingSchwartzShear n φ)

theorem locking_marginal_fourier (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) (t : ℝ) :
    Real.fourierIntegral (lockingMomentumMarginal n φ) t =
      Real.fourierIntegral φ (lockingDiagonal n t) := by
  let g : LockingSpace n → ℂ :=
    fun v => Real.fourierChar (-inner ℝ v (lockingDiagonal n t)) • φ v
  have hg : Integrable g := (Real.fourierIntegral_convergent_iff _).mpr φ.integrable
  have hi : Integrable (fun p : ℝ × LockingTail n =>
      Real.fourierChar (-(p.1*t)) • φ (lockingShear n p)) (volume.prod volume) := by
    have hc := (lockingShearMeasurePreserving n).integrable_comp_of_integrable hg
    change Integrable (fun p => g (lockingShear n p)) at hc
    simpa only [g, lockingDiagonal_inner, lockingShear_sum, Measure.volume_eq_prod] using hc
  symm
  calc
    Real.fourierIntegral φ (lockingDiagonal n t) = ∫ p : ℝ × LockingTail n,
        Real.fourierChar (-(p.1*t)) • φ (lockingShear n p) := by
      rw [Real.fourierIntegral_eq]
      simpa only [g, lockingDiagonal_inner, lockingShear_sum] using
        ((lockingShearMeasurePreserving n).integral_comp
          (lockingShear n).toHomeomorph.measurableEmbedding g).symm
    _ = ∫ s : ℝ, ∫ y : LockingTail n,
        Real.fourierChar (-(s*t)) • φ (lockingShear n (s,y)) := integral_prod _ hi
    _ = Real.fourierIntegral (lockingMomentumMarginal n φ) t := by
      rw [Real.fourierIntegral_eq]
      apply integral_congr_ae
      filter_upwards with s
      simp only [Circle.smul_def]
      rw [integral_smul]
      simp [lockingMomentumMarginal, schwartzMarginal, lockingSchwartzShear,
        RCLike.inner_apply, mul_comm]

theorem fourier_locking_normalized (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) :
    (∫ t : ℝ, Real.fourierIntegral φ (lockingDiagonal n t)) =
      ∫ y : LockingTail n, φ (WithLp.toLp 2 (Fin.cons (-∑ i, y i) y)) := by
  have hF : Integrable (Real.fourierIntegral (lockingMomentumMarginal n φ)) := by
    change Integrable (fun t => Real.fourierIntegral (lockingMomentumMarginal n φ) t)
    simp_rw [locking_marginal_fourier]
    exact locking_fourier_restriction_integrable n φ
  have hi := (schwartz_marginal_integrable (lockingSchwartzShear n φ)).fourier_inversion (v := 0) hF
    (schwartz_marginal_continuous (lockingSchwartzShear n φ)).continuousAt
  have hi0 : Real.fourierIntegralInv (Real.fourierIntegral (lockingMomentumMarginal n φ)) 0 =
      lockingMomentumMarginal n φ 0 := hi
  have hiz : (∫ t : ℝ, Real.fourierIntegral (lockingMomentumMarginal n φ) t) =
      lockingMomentumMarginal n φ 0 := by simpa [Real.fourierIntegralInv_eq] using hi0
  simp_rw [locking_marginal_fourier] at hiz
  simpa [lockingMomentumMarginal, schwartzMarginal, lockingSchwartzShear] using hiz

/-- Fourier transform with exactly the manuscript's kernel exp(-i κ·x). -/
def bareFourierTransform (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) (x : LockingSpace n) : ℂ :=
  ∫ κ : LockingSpace n, Complex.exp (-Complex.I * ((inner ℝ κ x : ℝ) : ℂ)) * φ κ

theorem bare_fourier_diagonal_rescale (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) (t : ℝ) :
    bareFourierTransform n φ (lockingDiagonal n t) =
      Real.fourierIntegral φ (lockingDiagonal n (t / (2 * Real.pi))) := by
  rw [bareFourierTransform, Real.fourierIntegral_eq']
  apply integral_congr_ae
  filter_upwards with κ
  simp only [lockingDiagonal_inner, smul_eq_mul]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

theorem bare_fourier_diagonal_integrable (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) :
    Integrable (fun t : ℝ => bareFourierTransform n φ (lockingDiagonal n t)) := by
  simp_rw [bare_fourier_diagonal_rescale]
  exact (locking_fourier_restriction_integrable n φ).comp_div
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)

/-- Equality of the two tempered-distribution actions on every Schwartz
test function: FT[∏_{j>0}δ(x_j-x_0)] = 2π δ(Σ_j κ_j), with the bare
coordinate-elimination normalization on both sides. -/
theorem fourier_locking_distribution (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) :
    (∫ t : ℝ, bareFourierTransform n φ (lockingDiagonal n t)) =
      (2 * Real.pi) • ∫ y : LockingTail n,
        φ (WithLp.toLp 2 (Fin.cons (-∑ i, y i) y)) := by
  simp_rw [bare_fourier_diagonal_rescale]
  rw [Measure.integral_comp_div (fun t => Real.fourierIntegral φ (lockingDiagonal n t)) (2 * Real.pi),
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos),
    fourier_locking_normalized]

end UV
