import UV.FermiCuspLaw

/-! The remaining exponential decay at large length is uniform in a
two-sided neighborhood of zero. -/
noncomputable section
open Real MeasureTheory Set
namespace UV.Length

def cap (h c p l : ℝ) := 2*exp (growth h 0) * (l^p * exp (-(c/2)*l))

theorem cap_int {c p : ℝ} (hc : 0 < c) (hp : -1 < p) (h : ℝ) :
    IntegrableOn (cap h c p) (Ioi 0) := by
  have e := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) hp le_rfl (half_pos hc)
  simp only [rpow_one] at e
  exact e.const_mul _

theorem critical_trace {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (θ : ℝ) :
    logTrace h l 0 θ - c4 h/l^4 ≤ growth h 0 := by
  have h4 := leading_pos hh
  have H (t : ℝ) (ht : 0 < t) (hs : t ≤ 1) :=
    ((le_abs_self _).trans (zero_mass_expansion hh ht θ)).trans
      (mul_le_of_le_one_left (winding_nonnegative hh) hs)
  simp only [growth,bulkError,zero_pow (by decide : 4 ≠ 0),mul_zero,zero_mul,zero_div,zero_add]
  rcases le_total l 1 with e|e
  · exact (H l hl e).trans (le_add_of_nonneg_right h4.le)
  have a := H 1 zero_lt_one le_rfl
  norm_num at a
  linarith [length_antitone hh zero_lt_one e 0 θ,div_pos h4 (pow_pos hl 4)]

theorem extension_pos (h c θ s : ℝ) {l : ℝ} (hl : 0 < l) : 0 < extended h c s θ l := by
  unfold extended baseLaw
  positivity

theorem extension_bound {h c l s θ : ℝ} (hh : 0 < h) (hc : 0 < c) (hl : 0 < l)
    (hs : |s| = 1) (hθ : θ ∈ chart h c) :
    extended h c s θ l ≤ cap h c (-(1/2)) l := by
  have e : -(l*(s*θ/h)) ≤ c/2*l := by
    rw [← neg_mul,show -l*(s*θ/h) = l*(-(s*θ)/h) by ring,mul_comm (c/2)]
    apply mul_le_mul_of_nonneg_left _ hl.le
    rw [div_le_iff₀ hh]
    have p := neg_le_abs (s*θ)
    rw [abs_mul,hs,one_mul] at p
    linarith [show |θ| < h*c/2 from hθ.2]
  have q : logTerm (l*(s*θ/h)) ≤ log 2+c/2*l := by
    unfold logTerm
    rw [← log_exp (c/2*l),←log_mul (by norm_num : (2:ℝ)≠0) (exp_pos _).ne']
    apply log_le_log (by positivity)
    linarith [exp_le_exp.mpr e,one_le_exp_iff.mpr (by positivity : (0:ℝ) ≤ c/2*l)]
  have i : -c*l-c4 h/l^4 + (stripped h l θ + logTerm (l*(s*θ/h))) ≤
      log 2+growth h 0 + (-(c/2)*l) := by
    unfold stripped
    linarith [critical_trace hh hl θ,log_pos (l*(|θ|/h))]
  have j := exp_le_exp.mpr i
  rw [exp_add (log 2+growth h 0),exp_add (log 2),exp_log (by norm_num : (0:ℝ)<2)] at j
  unfold extended cap baseLaw
  rw [mul_assoc,←exp_add,mul_left_comm (2*exp (growth h 0))]
  exact mul_le_mul_of_nonneg_left j (rpow_nonneg hl.le _)

theorem extension_int {h c s θ : ℝ} (hh : 0 < h) (hc : 0 < c) (hs : |s| = 1)
    (hθ : θ ∈ chart h c) : IntegrableOn (extended h c s θ) (Ioi 0) := by
  refine (cap_int hc (by norm_num : (-1:ℝ) < -(1/2)) h).mono' ?_ ?_
  · have f : Measurable (baseLaw h c) := by unfold baseLaw; fun_prop
    have g : Measurable (fun l : ℝ => logTerm (l*(|θ|/h))) := by unfold logTerm; fun_prop
    have j : Measurable (fun l : ℝ => logTerm (l*(s*θ/h))) := by unfold logTerm; fun_prop
    exact f.aestronglyMeasurable.mul (continuous_exp.comp_aestronglyMeasurable
      (((measurable_log hh 0 θ).sub g.aestronglyMeasurable).add j.aestronglyMeasurable))
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  rw [norm_of_nonneg (extension_pos _ _ _ _ hl).le]
  exact extension_bound hh hc hl hs hθ

end UV.Length
