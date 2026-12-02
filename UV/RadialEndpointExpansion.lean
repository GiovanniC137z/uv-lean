import UV.AlternatingExp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact finite endpoint enclosures for the literal radial integral J in
`eq:J-endpoint-expansion` and `eq:J-truncation-bound`. Only finite sums are
integrated. In particular, no positive exponential moment in r² is assumed. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology BigOperators

namespace UV

def radialEndpointIntegral (u a : ℝ) : ℝ :=
  ∫ r : ℝ in Ioi 0, r ^ 3 * Real.exp (-(a * r) - u * r ^ 2)

def radialEndpointPolynomial (N : ℕ) (u a : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    (-u) ^ n * ((2 * n + 3).factorial : ℝ) /
      ((n.factorial : ℝ) * a ^ (2 * n + 4))

theorem radial_exponential_nat_moment_integrable {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(a * r))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) (s := (n : ℝ)) (b := a) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) ha
  simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using h

theorem radial_exponential_nat_moment {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ r : ℝ in Ioi 0, r ^ n * Real.exp (-(a * r))) =
      (n.factorial : ℝ) / a ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := a) (by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  have hc : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by norm_num
  rw [hc, Real.rpow_natCast] at h
  simpa [div_eq_mul_inv, mul_comm] using h

theorem radialEndpointIntegral_integrable {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ 3 * Real.exp (-(a * r) - u * r ^ 2)) (Ioi 0) := by
  apply (radial_exponential_nat_moment_integrable ha 3).mono'
  · exact (by fun_prop : Continuous (fun r : ℝ =>
      r ^ 3 * Real.exp (-(a * r) - u * r ^ 2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    nlinarith [mul_nonneg hu (sq_nonneg r)]

theorem radialEndpointIntegral_zero {a : ℝ} (ha : 0 < a) :
    radialEndpointIntegral 0 a = 6 / a ^ 4 := by
  simpa [radialEndpointIntegral] using radial_exponential_nat_moment ha 3

theorem radialEndpointPolynomial_integral {a : ℝ} (ha : 0 < a) (N : ℕ) (u : ℝ) :
    IntegrableOn (fun r : ℝ => r ^ 3 * Real.exp (-(a * r)) *
      ∑ n ∈ Finset.range (N + 1), (-(u * r ^ 2)) ^ n / (n.factorial : ℝ)) (Ioi 0) ∧
    (∫ r : ℝ in Ioi 0, r ^ 3 * Real.exp (-(a * r)) *
      ∑ n ∈ Finset.range (N + 1), (-(u * r ^ 2)) ^ n / (n.factorial : ℝ)) =
      radialEndpointPolynomial N u a := by
  have term (r : ℝ) (n : ℕ) :
      r ^ 3 * Real.exp (-(a * r)) * ((-(u * r ^ 2)) ^ n / (n.factorial : ℝ)) =
        ((-u) ^ n / (n.factorial : ℝ)) *
          (r ^ (2 * n + 3) * Real.exp (-(a * r))) := by
    rw [show -(u * r ^ 2) = (-u) * r ^ 2 by ring, mul_pow, ← pow_mul, pow_add]
    ring
  have he : (fun r : ℝ => r ^ 3 * Real.exp (-(a * r)) *
      ∑ n ∈ Finset.range (N + 1), (-(u * r ^ 2)) ^ n / (n.factorial : ℝ)) =
      (fun r => ∑ n ∈ Finset.range (N + 1),
        ((-u) ^ n / (n.factorial : ℝ)) *
          (r ^ (2 * n + 3) * Real.exp (-(a * r)))) := by
    funext r
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => term r n)
  have hi (n : ℕ) : IntegrableOn (fun r : ℝ =>
      ((-u) ^ n / (n.factorial : ℝ)) *
        (r ^ (2 * n + 3) * Real.exp (-(a * r)))) (Ioi 0) :=
    (radial_exponential_nat_moment_integrable ha _).const_mul _
  rw [he]
  refine ⟨integrable_finset_sum _ (fun n _ => hi n), ?_⟩
  rw [integral_finset_sum _ (fun n _ => hi n)]
  unfold radialEndpointPolynomial
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul, radial_exponential_nat_moment ha]
  simp only [Nat.add_assoc]
  ring

/-- The exact finite-order signed enclosure in the manuscript. -/
theorem radialEndpointIntegral_signed_enclosure {a u : ℝ}
    (ha : 0 < a) (hu : 0 ≤ u) (N : ℕ) :
    0 ≤ (-1 : ℝ) ^ (N + 1) *
      (radialEndpointIntegral u a - radialEndpointPolynomial N u a) ∧
    (-1 : ℝ) ^ (N + 1) *
      (radialEndpointIntegral u a - radialEndpointPolynomial N u a) ≤
      ((2 * N + 5).factorial : ℝ) /
        (((N + 1).factorial : ℝ) * a ^ (2 * N + 6)) * u ^ (N + 1) := by
  let W : ℝ → ℝ := fun r => r ^ 3 * Real.exp (-(a * r))
  let T : ℝ → ℝ := fun r => ∑ n ∈ Finset.range (N + 1),
    (-(u * r ^ 2)) ^ n / (n.factorial : ℝ)
  let E : ℝ → ℝ := fun r => (-1 : ℝ) ^ (N + 1) *
    (W r * Real.exp (-(u * r ^ 2)) - W r * T r)
  have hExp : IntegrableOn (fun r => W r * Real.exp (-(u * r ^ 2))) (Ioi 0) := by
    convert radialEndpointIntegral_integrable hu ha using 1
    funext r
    simp [W, mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  obtain ⟨hTi, hT⟩ := radialEndpointPolynomial_integral ha N u
  have hEi : IntegrableOn E (Ioi 0) := (hExp.sub hTi).const_mul _
  have hUeq (r : ℝ) : W r * ((u * r ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) =
      (u ^ (N + 1) / ((N + 1).factorial : ℝ)) *
        (r ^ (2 * N + 5) * Real.exp (-(a * r))) := by
    simp only [W, mul_pow, ← pow_mul]
    rw [show 2 * N + 5 = 2 * (N + 1) + 3 by omega, pow_add]
    ring
  have hUi : IntegrableOn (fun r => W r *
      ((u * r ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ))) (Ioi 0) := by
    simp_rw [hUeq]
    exact (radial_exponential_nat_moment_integrable ha _).const_mul _
  have hpoint : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ E r ∧ E r ≤ W r * ((u * r ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    obtain ⟨hlo, hhi⟩ := exp_neg_signed_taylor_remainder (mul_nonneg hu (sq_nonneg r)) N
    have hr' : 0 < r := hr
    have hw : 0 ≤ W r := by dsimp [W]; positivity
    have he : E r = W r * ((-1 : ℝ) ^ (N + 1) * (Real.exp (-(u * r ^ 2)) - T r)) := by
      dsimp [E]; ring
    rw [he]
    exact ⟨mul_nonneg hw hlo, mul_le_mul_of_nonneg_left hhi hw⟩
  have hEeq : (∫ r : ℝ in Ioi 0, E r) = (-1 : ℝ) ^ (N + 1) *
      (radialEndpointIntegral u a - radialEndpointPolynomial N u a) := by
    rw [show E = (fun r => (-1 : ℝ) ^ (N + 1) *
      (W r * Real.exp (-(u * r ^ 2)) - W r * T r)) from rfl,
      integral_const_mul, integral_sub hExp hTi, hT]
    congr 2
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    simp [W, mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  have hUint : (∫ r : ℝ in Ioi 0, W r *
      ((u * r ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ))) =
      ((2 * N + 5).factorial : ℝ) /
        (((N + 1).factorial : ℝ) * a ^ (2 * N + 6)) * u ^ (N + 1) := by
    simp_rw [hUeq]
    rw [integral_const_mul, radial_exponential_nat_moment ha]
    simp only [Nat.add_assoc]
    ring
  exact ⟨hEeq ▸ integral_nonneg_of_ae (hpoint.mono fun _ h => h.1),
    hEeq ▸ hUint ▸ integral_mono_ae hEi hUi (hpoint.mono fun _ h => h.2)⟩

/-- The displayed cubic endpoint expansion, with its explicit fourth-order
remainder valid on the entire nonnegative u-axis. -/
theorem radialEndpointIntegral_cubic_enclosure {a u : ℝ}
    (ha : 0 < a) (hu : 0 ≤ u) :
    0 ≤ radialEndpointIntegral u a -
      (6 / a ^ 4 - 120 * u / a ^ 6 + 2520 * u ^ 2 / a ^ 8 - 60480 * u ^ 3 / a ^ 10) ∧
    radialEndpointIntegral u a -
      (6 / a ^ 4 - 120 * u / a ^ 6 + 2520 * u ^ 2 / a ^ 8 - 60480 * u ^ 3 / a ^ 10) ≤
        1663200 * u ^ 4 / a ^ 12 := by
  have h := radialEndpointIntegral_signed_enclosure ha hu 3
  norm_num [radialEndpointPolynomial, Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> ring_nf at * <;> linarith [h.1, h.2]

end UV
