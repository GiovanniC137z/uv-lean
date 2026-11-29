import UV.ContinueWilsonChargedConvolution
import Mathlib.Analysis.Fourier.PoissonSummation

/-! The actual oscillatory length integral uses angular axial frequencies on
the period-2π carrier. A smooth compact window may contain both powers of h
from zero marks and inverse powers from the Dirac hop. -/

noncomputable section
open Real Finset Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology ContDiff
namespace UV

def wilsonLengthCharacter (v : ℝ → ℂ) (q : ℤ) : ℂ :=
  ∫ h : ℝ, Complex.exp ((((q:ℝ)*h:ℝ):ℂ)*Complex.I) * v h

theorem wilson_length_character_fourier (v : ℝ → ℂ) (q : ℤ) :
    wilsonLengthCharacter v q = 𝓕 v (-(q:ℝ)/(2*π)) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  unfold wilsonLengthCharacter
  congr 1; funext h
  rw [smul_eq_mul]
  congr 3
  field_simp

theorem wilson_length_fourier_summable (v : 𝓢(ℝ,ℂ)) :
    (∑' q : ℤ, ENNReal.ofReal ‖wilsonLengthCharacter v q‖) < ⊤ := by
  let V := SchwartzMap.fourierTransformCLM ℂ v
  let x := fun q : ℤ => -(q:ℝ)/(2*π)
  let C := SchwartzMap.seminorm ℂ 0 0 V + (2*π)^2 * SchwartzMap.seminorm ℂ 2 0 V
  have bound (q : ℤ) : ‖wilsonLengthCharacter v q‖ ≤ C * (1/(1+(q:ℝ)^2)) := by
    rw [wilson_length_character_fourier]
    change ‖V (x q)‖ ≤ _
    have h0 := SchwartzMap.norm_le_seminorm ℂ V (x q)
    have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℂ V 2 (x q)
    rw [Real.norm_eq_abs,sq_abs] at h2
    have hx : (2*π)^2 * (x q)^2 = (q:ℝ)^2 := by dsimp [x]; field_simp
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [C]
    calc
      _ = ‖V (x q)‖ + (2*π)^2*((x q)^2*‖V (x q)‖) := by rw [←mul_assoc,hx]; ring
      _ ≤ _ := add_le_add h0 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hc : 0≤C := by dsimp [C]; positivity
  apply lt_of_le_of_lt (b:=ENNReal.ofReal C*(∑' q : ℤ, ENNReal.ofReal (1/(1+(q:ℝ)^2))))
  · rw [←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun q =>
      (ENNReal.ofReal_le_ofReal (bound q)).trans_eq (ENNReal.ofReal_mul hc)
  · rw [wilson_axis_sum_finite]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Extending a weighted compact window over the line is smooth, since
its support stays away from the origin even for negative powers. -/
theorem wilson_length_window {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : Function.support u ⊆ Icc (1:ℝ) 2) (a b : ℕ) :
    let v := fun h : ℝ => u h * (h:ℂ)^a / (h:ℂ)^b
    HasCompactSupport v ∧ ContDiff ℝ ∞ v := by
  intro v
  have hsup : Function.support v ⊆ Icc (1:ℝ) 2 := by
    intro h hh
    apply hs
    contrapose! hh
    simp [v,Function.notMem_support.mp hh]
  constructor
  · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport v) (closure_minimal hsup isClosed_Icc)
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x=0
    · subst x
      have he : v =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show (0:ℝ)<1 by norm_num)] with h hh
        exact Function.notMem_support.mp (fun h' => (not_le.mpr hh) (hsup h').1)
      exact contDiffAt_const.congr_of_eventuallyEq he
    · have hi : ContDiffAt ℝ ∞ (fun h : ℝ => ((h⁻¹ : ℝ) : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_id.inv hx)
      simpa only [v,div_eq_mul_inv,←inv_pow,Complex.ofReal_inv] using
        ((hu.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.pow a)).mul (hi.pow b))

theorem wilson_weighted_window_fourier {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : Function.support u ⊆ Icc (1:ℝ) 2) (a b : ℕ) :
    (∑' q : ℤ, ENNReal.ofReal ‖wilsonLengthCharacter (fun h : ℝ => u h*(h:ℂ)^a/(h:ℂ)^b) q‖) < ⊤ := by
  obtain ⟨hc,hd⟩ := wilson_length_window hu hs a b
  exact wilson_length_fourier_summable (hc.toSchwartzMap hd)

end UV
