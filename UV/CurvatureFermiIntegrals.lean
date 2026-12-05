import UV.ExponentialNaturalMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! The two radial Fermi integrals in the short-depth curvature determinant
and edge trace. Absolute summability of the integrated terms justifies each
series exchange, including at the open lower endpoint. -/
noncomputable section
open MeasureTheory Set Real

namespace UV

private def shiftedPower (k n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)^k

private theorem shifted_power_hasSum {k : ℕ} (hk : 1 < k) :
    HasSum (shiftedPower k) (∑' n : ℕ, 1/(n : ℝ)^k) := by
  have H := (Real.summable_one_div_nat_pow.mpr hk).hasSum
  have hs := (hasSum_nat_add_iff' (f := fun n : ℕ => 1/(n:ℝ)^k) 1).mpr H
  change HasSum (fun n : ℕ => 1 / ((n : ℝ)+1)^k) _
  simpa [zero_pow (by omega : k ≠ 0)] using hs

private theorem alternating_shifted_power {k : ℕ} (hk : 1 < k) :
    HasSum (fun n => (-1 : ℝ)^n * shiftedPower k n)
      ((1 - 2 / (2 : ℝ)^k) * ∑' n : ℕ, 1/(n : ℝ)^k) := by
  let Z := ∑' n : ℕ, 1/(n : ℝ)^k
  have H := shifted_power_hasSum hk
  have O : HasSum (fun n => shiftedPower k (2*n+1)) (Z / (2:ℝ)^k) := by
    apply (H.div_const ((2:ℝ)^k)).congr_fun
    intro n
    simp only [shiftedPower, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2*(n:ℝ)+1+1 = ((n:ℝ)+1)*2 by ring,mul_pow]
    ring
  have E := (H.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))).hasSum
  have HU := H.unique (E.even_add_odd O)
  have E' : HasSum (fun n => (-1:ℝ)^(2*n) * shiftedPower k (2*n))
      (∑' n, shiftedPower k (2*n)) := by
    simpa only [even_two, Even.mul_right, Even.neg_pow,one_pow,one_mul] using E
  have O' : HasSum (fun n => (-1:ℝ)^(2*n+1) * shiftedPower k (2*n+1)) (-(Z/2^k)) := by
    simpa only [pow_succ, even_two, Even.mul_right, Even.neg_pow, one_pow, one_mul, neg_one_mul] using O.neg
  have HA := HasSum.even_add_odd (f := fun n => (-1:ℝ)^n * shiftedPower k n) E' O'
  convert HA using 1
  change (1-2/(2:ℝ)^k)*Z = _
  change Z = (∑' n, shiftedPower k (2*n)) + Z/(2:ℝ)^k at HU
  linarith [show (1-2/(2:ℝ)^k)*Z = Z - 2*(Z/(2:ℝ)^k) by ring]

private def fermiSeriesTerm (d j n : ℕ) (r : ℝ) : ℝ :=
  ((-1:ℝ)^n / ((n:ℝ)+1)^j) * (r^d * exp (-(2*((n:ℝ)+1))*r))

private theorem fermi_integral_series (d j : ℕ) (hk : 1 < d+1+j) :
    (∫ r : ℝ in Ioi 0, ∑' n, fermiSeriesTerm d j n r) =
      ((d.factorial : ℝ)/2^(d+1)) * ((1 - 2/(2:ℝ)^(d+1+j)) *
        ∑' n : ℕ, 1/(n:ℝ)^(d+1+j)) := by
  let C := (d.factorial : ℝ)/2^(d+1)
  have hi (n : ℕ) : IntegrableOn (fermiSeriesTerm d j n) (Ioi 0) :=
    (exponential_natural_moment_integrable d (s := 2*((n:ℝ)+1)) (by positivity)).const_mul _
  have ht (n : ℕ) : (∫ r : ℝ in Ioi 0, fermiSeriesTerm d j n r) =
      C * ((-1:ℝ)^n * shiftedPower (d+1+j) n) := by
    unfold fermiSeriesTerm
    rw [integral_const_mul,exponential_natural_moment_integral d (by positivity),mul_pow]
    unfold C shiftedPower
    rw [pow_add _ (d+1) j]
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  have hn (n : ℕ) : (∫ r : ℝ in Ioi 0, ‖fermiSeriesTerm d j n r‖) =
      C * shiftedPower (d+1+j) n := by
    calc
      _ = ∫ r : ℝ in Ioi 0, ((1:ℝ)/((n:ℝ)+1)^j) * (r^d * exp (-(2*((n:ℝ)+1))*r)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hp : 0 < r := hr
        simp [fermiSeriesTerm,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos (exp_pos _), abs_of_pos (by positivity : (0:ℝ)<n+1)]
      _ = _ := by
        rw [integral_const_mul,exponential_natural_moment_integral d (by positivity),mul_pow]
        unfold C shiftedPower
        rw [pow_add _ (d+1) j]
        simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
        ring
  have hs := (shifted_power_hasSum hk).summable.mul_left C
  have hsum := hasSum_integral_of_summable_integral_norm hi (hs.congr fun n => (hn n).symm)
  apply hsum.unique
  exact ((alternating_shifted_power hk).mul_left C).congr_fun ht

private theorem fermi_exp_pow (r : ℝ) (n : ℕ) :
    exp (-(2*((n:ℝ)+1))*r) = exp (-2*r)^(n+1) := by
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem fermi_log_series {r : ℝ} (hr : 0 < r) :
    HasSum (fun n => fermiSeriesTerm 3 1 n r) (r^3 * log (1 + exp (-2*r))) := by
  let q := exp (-2*r)
  have hq : 0 < q := exp_pos _
  have hlt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have H := (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |(-q)| < 1 by simpa [abs_of_pos hq] using hlt)).neg.mul_left (r^3)
  have ht : -( -log (1 - -q)) = log (1+q) := by ring_nf
  rw [ht] at H
  apply H.congr_fun
  intro n
  simp only [fermiSeriesTerm,fermi_exp_pow,pow_one,←neg_one_mul q,mul_pow]
  dsimp only [q]
  ring

private theorem fermi_edge_series {r : ℝ} (hr : 0 < r) :
    HasSum (fun n => fermiSeriesTerm 1 0 n r) (r / (exp (2*r)+1)) := by
  let q := exp (-2*r)
  have hq : 0 < q := exp_pos _
  have hlt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have H := (hasSum_geometric_of_norm_lt_one
    (show ‖-q‖ < 1 by simpa [Real.norm_eq_abs,abs_of_pos hq] using hlt)).mul_left (r*q)
  have hqe : q * exp (2*r) = 1 := by dsimp only [q]; rw [← exp_add]; ring_nf; simp
  have hc : r*q * (1- -q)⁻¹ = r/(exp (2*r)+1) := by
    have hp : 0 < exp (2*r)+1 := by positivity
    have hp' : 0 < 1- -q := by linarith
    calc
      _ = (r*q)/(1+q) := by ring
      _ = r/(exp (2*r)+1) := by
        rw [div_eq_div_iff (by linarith : 1+q ≠ 0) hp.ne']
        linear_combination r*hqe
  rw [hc] at H
  apply H.congr_fun
  intro n
  simp only [fermiSeriesTerm,fermi_exp_pow,pow_zero,div_one,pow_one,←neg_one_mul q,mul_pow]
  dsimp only [q]
  ring

/-- The determinant radial constant, in the normalization before the
four-dimensional sphere area and the number of charge channels. -/
theorem curvature_fermi_log_radial :
    (∫ r : ℝ in Ioi 0, r^3 * log (1+exp (-2*r))) = (45/128:ℝ) * (riemannZeta 5).re := by
  have hz : riemannZeta 5 = ((∑' n : ℕ, 1/(n:ℝ)^5 : ℝ) : ℂ) := by
    rw [show (5:ℂ) = ((5:ℕ):ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by norm_num), Complex.ofReal_tsum]
    congr 1
    ext n
    push_cast
    rfl
  rw [hz,Complex.ofReal_re]
  calc
    _ = ∫ r : ℝ in Ioi 0, ∑' n, fermiSeriesTerm 3 1 n r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact (fermi_log_series hr).tsum_eq.symm
    _ = _ := by rw [fermi_integral_series 3 1 (by decide)]; norm_num [Nat.factorial]; ring

/-- The tadpole radial constant with the same positive-radius measure. -/
theorem curvature_fermi_edge_radial :
    (∫ r : ℝ in Ioi 0, r/(exp (2*r)+1)) = π^2/48 := by
  calc
    _ = ∫ r : ℝ in Ioi 0, ∑' n, fermiSeriesTerm 1 0 n r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact (fermi_edge_series hr).tsum_eq.symm
    _ = _ := by
      rw [fermi_integral_series 1 0 (by decide)]
      norm_num only [Nat.factorial, Nat.cast_one, Nat.reduceAdd, Nat.reduceMul]
      rw [hasSum_zeta_two.tsum_eq]
      ring

end UV
