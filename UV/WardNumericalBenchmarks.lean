import UV.WardZeroNumericalCertificate
import UV.WardHalfNumericalCertificate
import UV.WardOneNumericalCertificate
import UV.WardTwoNumericalCertificate
import UV.WardQuadraticReduction
import Mathlib.Analysis.Real.Pi.Bounds

/-! Certified intervals for every printed Ward coefficient benchmark.
All integral reductions and all polynomial moment arithmetic are proved. -/
noncomputable section
open MeasureTheory Set Real
namespace UV

theorem oqedWard_zero_decimal :
    (0.00377474573795 : ℝ) < qedKappa (kernel 1 0) 1 1 ∧
      qedKappa (kernel 1 0) 1 1 < 0.00377474573801 := by
  rw [oqed_unit_kappa_quadratic_stieltjes (by norm_num : (0 : ℝ) ≤ 0)]
  norm_num only
  obtain ⟨hlo, hhi⟩ := wardQuadraticStieltjes_zero_decimal
  have hπlo : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d20, Real.pi_pos]
  have hπhi : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by
    nlinarith [Real.pi_lt_d20, Real.pi_pos]
  have hden : 0 < 16 * Real.pi ^ 2 := by positivity
  constructor
  · apply (lt_div_iff₀ hden).mpr
    nlinarith
  · apply (div_lt_iff₀ hden).mpr
    nlinarith

theorem oqedWard_half_decimal :
    (0.00819673039897 : ℝ) < qedKappa (kernel 1 (1 / 2)) 1 1 ∧
      qedKappa (kernel 1 (1 / 2)) 1 1 < 0.00819673039924 := by
  rw [oqed_unit_kappa_quadratic_stieltjes (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num only
  obtain ⟨hlo, hhi⟩ := wardQuadraticStieltjes_half_decimal
  have hπlo : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d20, Real.pi_pos]
  have hπhi : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by
    nlinarith [Real.pi_lt_d20, Real.pi_pos]
  have hden : 0 < 16 * Real.pi ^ 2 := by positivity
  constructor
  · apply (lt_div_iff₀ hden).mpr
    nlinarith
  · apply (div_lt_iff₀ hden).mpr
    nlinarith

theorem oqedWard_one_decimal :
    (0.01335774831474 : ℝ) < qedKappa (kernel 1 1) 1 1 ∧
      qedKappa (kernel 1 1) 1 1 < 0.01335774831476 := by
  rw [oqed_unit_kappa_quadratic_stieltjes (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num only
  obtain ⟨hlo, hhi⟩ := wardQuadraticStieltjes_one_decimal
  have hπlo : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d20, Real.pi_pos]
  have hπhi : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by
    nlinarith [Real.pi_lt_d20, Real.pi_pos]
  have hden : 0 < 16 * Real.pi ^ 2 := by positivity
  constructor
  · apply (lt_div_iff₀ hden).mpr
    nlinarith
  · apply (div_lt_iff₀ hden).mpr
    nlinarith

theorem oqedWard_two_decimal :
    (0.02460248426193 : ℝ) < qedKappa (kernel 1 2) 1 1 ∧
      qedKappa (kernel 1 2) 1 1 < 0.02460248426205 := by
  rw [oqed_unit_kappa_quadratic_stieltjes (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num only
  obtain ⟨hlo, hhi⟩ := wardQuadraticStieltjes_two_decimal
  have hπlo : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d20, Real.pi_pos]
  have hπhi : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by
    nlinarith [Real.pi_lt_d20, Real.pi_pos]
  have hden : 0 < 16 * Real.pi ^ 2 := by positivity
  constructor
  · apply (lt_div_iff₀ hden).mpr
    nlinarith
  · apply (div_lt_iff₀ hden).mpr
    nlinarith

theorem qedKappa_charge_ratio (F : ℝ → ℝ) (m : ℝ) {e : ℝ} (he : e ≠ 0) :
    qedKappa F m e / e ^ 2 = qedKappa F m 1 := by
  unfold qedKappa
  field_simp [he]

theorem oqedWard_printed_benchmarks {e : ℝ} (he : e ≠ 0) :
    |qedKappa (kernel 1 0) 1 e / e ^ 2 - 0.003774745738| < 0.0000000000005 ∧
    |qedKappa (kernel 1 (1 / 2)) 1 e / e ^ 2 - 0.008196730399| < 0.0000000000005 ∧
    |qedKappa (kernel 1 1) 1 e / e ^ 2 - 0.013357748315| < 0.0000000000005 ∧
    |qedKappa (kernel 1 2) 1 e / e ^ 2 - 0.024602484262| < 0.0000000000005 := by
  simp only [qedKappa_charge_ratio _ _ he, abs_lt]
  obtain ⟨h0l, h0u⟩ := oqedWard_zero_decimal
  obtain ⟨hhl, hhu⟩ := oqedWard_half_decimal
  obtain ⟨h1l, h1u⟩ := oqedWard_one_decimal
  obtain ⟨h2l, h2u⟩ := oqedWard_two_decimal
  constructor
  · constructor <;> linarith
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

end UV
