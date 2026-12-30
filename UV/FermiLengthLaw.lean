import UV.FermiAngleIntegral
import UV.FermiLengthExpansion

/-! Critical boundary preparation on the positive half-line. -/
noncomputable section
open Real MeasureTheory Set
open UV.FurtherBoundaryCollar (stretched_exponential_integrableOn)
namespace UV.Length

def envelope (c a K p l : ℝ) := l^p * exp (K-c*l-a/l^2)

theorem envelope_pos (c a K p : ℝ) {l : ℝ} (hl : 0 < l) : 0 < envelope c a K p l := by
  unfold envelope
  positivity

theorem integrable_envelope {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (K p : ℝ) :
    IntegrableOn (envelope c a K p) (Ioi 0) := by
  have he : Measurable (envelope c a K p) := by unfold envelope; fun_prop
  rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have hi := stretched_exponential_integrableOn (T:=1) (by norm_num : (0:ℝ)<↑(2:ℕ)) ha (-p)
    refine (hi.const_mul (exp K)).mono' he.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with l hl
    rw [norm_of_nonneg (envelope_pos _ _ _ _ hl.1).le,envelope,neg_neg,rpow_neg hl.1.le,rpow_natCast,
      mul_left_comm (exp K),← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      rw [← div_eq_mul_inv,neg_div];linarith [mul_pos hc hl.1])) (rpow_nonneg hl.1.le p)
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=max p 0) (b:=c)
    (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (le_max_right _ _)) le_rfl hc
  refine ((hi.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (exp K)).mono'
    he.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (1:ℝ)) measurableSet_Ioi] with l hl
  have hl0 : 0 < l := zero_lt_one.trans hl
  rw [norm_of_nonneg (envelope_pos _ _ _ _ hl0).le,envelope,rpow_one,mul_left_comm (exp K),←exp_add]
  exact mul_le_mul (rpow_le_rpow_of_exponent_le (le_of_lt hl) (le_max_left _ _))
    (exp_le_exp.mpr (by rw [neg_mul,← sub_eq_add_neg];exact sub_le_self _ (by positivity)))
    (exp_pos _).le (by positivity)

def growth (h m : ℝ) := bulkError h m + windingConstant h + c4 h
def margin (h m : ℝ) := min (c4 h) (c2 h m)

theorem winding_nonnegative {h : ℝ} (hh : 0 < h) : 0 ≤ windingConstant h := by
  simpa only [one_mul] using (abs_nonneg _).trans (winding_bound hh zero_lt_one 0 0)

theorem margin_pos {h m : ℝ} (hh : 0 < h) (hm : 0 < m) : 0 < margin h m :=
  lt_min (leading_pos hh) (mass_pos hh hm)

theorem growth_nonneg {h : ℝ} (hh : 0 < h) (m : ℝ) : 0 ≤ growth h m := by
  have q : 0 ≤ bulkError h m := by
    have := (show 0 ≤ log 2 from log_nonneg (by norm_num))
    unfold bulkError volumeFactor
    positivity
  exact add_nonneg (add_nonneg q (winding_nonnegative hh)) (leading_pos hh).le

end UV.Length
