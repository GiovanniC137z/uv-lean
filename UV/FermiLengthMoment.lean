import UV.ExponentialNaturalMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues

/-! Mellin moments of the Fermi logarithm. The integrated error after
truncating the lower interval will be controlled separately. -/
noncomputable section
open Set Real MeasureTheory
namespace UV.Length

def eta (s : ℕ) := ∑' n : ℕ, (-1:ℝ)^n/((n:ℝ)+1)^s
def logTerm (x : ℝ) := log (1+exp (-x))
private def summand (p j : ℕ) (x : ℝ) :=
  ((-1:ℝ)^j/((j:ℝ)+1)) * (x^p*exp (-((j:ℝ)+1)*x))

theorem log_pos (x : ℝ) : 0 < logTerm x := Real.log_pos (by linarith [exp_pos (-x)])

theorem log_le {x : ℝ} (hx : 0 ≤ x) : logTerm x ≤ log 2 := by
  unfold logTerm
  apply log_le_log (by positivity)
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

theorem log_integrable (p : ℕ) : IntegrableOn (fun x => x^p*logTerm x) (Ioi 0) := by
  refine (exponential_natural_moment_integrable p zero_lt_one).mono' ?_ ?_
  · exact (show Measurable (fun x => x^p*logTerm x) by unfold logTerm; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with x hx
  have h : 0 < x := hx
  have hn := log_pos x
  rw [norm_of_nonneg (by positivity : 0 ≤ x^p*logTerm x),neg_one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold logTerm
  linarith [log_le_sub_one_of_pos (show 0 < 1+exp (-x) by positivity)]

private theorem series (p : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun j => summand p j x) (x^p*logTerm x) := by
  let q := exp (-x)
  have hq : 0 < q := exp_pos _
  have ht : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |(-q)| < 1 by simpa [abs_of_pos hq] using ht)).neg.mul_left (x^p)
  rw [show -(-log (1- -q)) = log (1+q) by ring_nf] at h
  apply h.congr_fun
  intro j
  have hc : exp (-((j:ℝ)+1)*x) = q^(j+1) := by
    unfold q
    rw [←exp_nat_mul]; push_cast; ring_nf
  simp only [summand,hc,←neg_one_mul q,mul_pow]
  ring

theorem fermi_moment (p : ℕ) :
    (∫ x in Ioi (0:ℝ), x^p*logTerm x) = (p.factorial:ℝ)*eta (p+2) := by
  have hi (j : ℕ) : IntegrableOn (summand p j) (Ioi 0) :=
    (exponential_natural_moment_integrable p (by positivity : 0 < (j:ℝ)+1)).const_mul _
  have he (j : ℕ) : (∫ x in Ioi (0:ℝ), summand p j x) =
      (p.factorial:ℝ)*((-1:ℝ)^j/((j:ℝ)+1)^(p+2)) := by
    unfold summand
    rw [integral_const_mul,exponential_natural_moment_integral p (by positivity),
      pow_succ _ (p+1)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hn (j : ℕ) : (∫ x in Ioi (0:ℝ), ‖summand p j x‖) =
      (p.factorial:ℝ)*(1/((j:ℝ)+1)^(p+2)) := by
    calc
      _ = ∫ x in Ioi (0:ℝ), (1/((j:ℝ)+1))*(x^p*exp (-((j:ℝ)+1)*x)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have h : 0 < x := hx
        simp [summand,Real.norm_eq_abs,abs_of_pos h,abs_of_pos (exp_pos _),
          abs_of_pos (by positivity : 0 < (j:ℝ)+1)]
      _ = _ := by
        rw [integral_const_mul,exponential_natural_moment_integral p (by positivity),
          pow_succ _ (p+1)]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
  have hs : Summable (fun j : ℕ => 1/((j:ℝ)+1)^(p+2)) := by
    simpa using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < p+2 by omega)))
  have hsum := hasSum_integral_of_summable_integral_norm hi
    ((hs.mul_left (p.factorial:ℝ)).congr (fun j => (hn j).symm))
  unfold eta
  rw [←tsum_mul_left]
  simp_rw [← he]
  rw [hsum.tsum_eq]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (series p hx).tsum_eq.symm

end UV.Length
