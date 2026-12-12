import UV.CurvatureFermiIntegrals
import UV.DepthAsymptotics

noncomputable section
namespace UV.SlabLog
open MeasureTheory Set Real

def term (n : ℕ) (r : ℝ) := (1/((n:ℝ)+1)) * (r^3 * exp (-(2*((n:ℝ)+1))*r))

theorem series {r : ℝ} (hr : 0 < r) :
    HasSum (fun n => term n r) (-(r^3 * log (1-exp (-2*r)))) := by
  have h : |exp (-2*r)| < 1 := by
    rw [abs_of_pos (exp_pos _),exp_lt_one_iff]
    linarith
  have a := (Real.hasSum_pow_div_log_of_abs_lt_one h).mul_left (r^3)
  rw [mul_neg] at a
  apply a.congr_fun
  intro n
  rw [term,← Real.exp_nat_mul,show ((n+1:ℕ):ℝ)*(-2*r) = -(2*((n:ℝ)+1))*r by push_cast; ring]
  ring

theorem zeta_five : (riemannZeta 5).re = ∑' n : ℕ, 1/(n:ℝ)^5 := by
  have hz : riemannZeta 5 = ((∑' n : ℕ, 1/(n:ℝ)^5 : ℝ) : ℂ) := by
    rw [show (5:ℂ) = ((5:ℕ):ℂ) by norm_num,zeta_nat_eq_tsum_of_gt_one (by norm_num),Complex.ofReal_tsum]
    congr 1
    ext n
    push_cast
    rfl
  rw [hz,Complex.ofReal_re]

theorem zeta_pos : 0 < (riemannZeta 5).re := by
  rw [zeta_five]
  exact (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (5:ℕ))).tsum_pos
    (fun _ => by positivity) 1 (by norm_num)

theorem bose_log :
    (∫ r : ℝ in Ioi 0, r^3*log (1-exp (-2*r))) = -(3/8:ℝ)*(riemannZeta 5).re := by
  have hz : HasSum (fun n : ℕ => 1/((n:ℝ)+1)^5) (riemannZeta 5).re := by
    rw [zeta_five]
    have hs := (hasSum_nat_add_iff' (f:=fun n : ℕ => 1/(n:ℝ)^5) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (5:ℕ))).hasSum
    simpa using hs
  have hi (n : ℕ) : IntegrableOn (term n) (Ioi 0) :=
    (exponential_natural_moment_integrable 3 (s:=2*((n:ℝ)+1)) (by positivity)).const_mul _
  have ht (n : ℕ) : (∫ r in Ioi 0, term n r) = (3/8)*(1/((n:ℝ)+1)^5) := by
    unfold term
    rw [integral_const_mul,exponential_natural_moment_integral 3 (by positivity)]
    norm_num [Nat.factorial]
    field_simp
    ring
  have hn (n : ℕ) : (∫ r in Ioi 0, ‖term n r‖) = (3/8)*(1/((n:ℝ)+1)^5) := by
    rw [← ht]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change 0 < r at hr
    exact Real.norm_of_nonneg (by unfold term; positivity)
  have hh := hz.mul_left (3/8:ℝ)
  have h := hasSum_integral_of_summable_integral_norm hi
    (hh.summable.congr fun n => (hn n).symm)
  have hv := h.unique (hh.congr_fun ht)
  rw [neg_mul,← hv,← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hr => by rw [(series hr).tsum_eq,neg_neg]

theorem bose_int : IntegrableOn (fun r : ℝ => r^3*log (1-exp (-2*r))) (Ioi 0) := by
  by_contra hn
  have h := bose_log
  rw [integral_undef hn] at h
  nlinarith [zeta_pos]

theorem fermi_int : IntegrableOn (fun r : ℝ => r^3*log (1+exp (-2*r))) (Ioi 0) := by
  by_contra hn
  have h := curvature_fermi_log_radial
  rw [integral_undef hn] at h
  nlinarith [zeta_pos]

end UV.SlabLog
