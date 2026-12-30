import UV.RootMidpointTail

/-! Sharp power/log integral test, including equality of both orders. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace UV.RootVisits

def pull (d p u : ℝ) := u^p * exp (-d*u)
def logPower (T d p t : ℝ) := t^(d-1) * log (T/t)^p

theorem pull_test (d p : ℝ) :
    IntegrableOn (pull d p) (Ioi 1) ↔ 0 < d ∨ d = 0 ∧ p < -1 := by
  rcases lt_trichotomy d 0 with h|h|h
  · have no : ¬ IntegrableOn (pull d p) (Ioi 1) := by
      intro hI
      have e := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p) (-d) (neg_pos.mpr h)
      obtain ⟨B,b⟩ := eventually_atTop.mp (e.eventually_lt_const zero_lt_one)
      suffices i : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi (max B 1)) by
        have j := (integrableOn_const_iff).mp i
        simp at j
      refine (hI.mono_set (Ioi_subset_Ioi (le_max_right B _))).mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem (s:=Ioi (max B 1)) measurableSet_Ioi] with u hu
      have hu0 : 0 < u := (lt_max_of_lt_right zero_lt_one).trans hu
      have q := b u ((le_max_left _ _).trans (le_of_lt hu))
      rw [rpow_neg hu0.le,neg_mul,exp_neg,←mul_inv] at q
      rw [norm_one,pull]
      exact ((inv_lt_one₀ (by positivity : 0 < u^p*exp (-d*u))).mp q).le
    simp [no,h.ne,not_lt_of_ge h.le]
  · subst d
    unfold pull
    simp [integrableOn_Ioi_rpow_iff zero_lt_one]
  have e := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=max p 0) (b:=d)
    (by linarith [le_max_right p (0:ℝ)]) le_rfl h
  simp only [rpow_one] at e
  refine iff_of_true ?_ (.inl h)
  refine (e.mono_set (Ioi_subset_Ioi zero_le_one)).mono' (by unfold pull;fun_prop) ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (1:ℝ)) measurableSet_Ioi] with u hu
  rw [pull,norm_of_nonneg (mul_nonneg (rpow_nonneg (zero_le_one.trans (le_of_lt hu)) p)
    (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (le_of_lt hu)
    (le_max_left p _)) (exp_pos _).le

theorem log_chart {T : ℝ} (hT : 0 < T) :
    (fun u => T*exp (-u)) '' Ioi (1:ℝ) = Ioo 0 (T/exp 1) := by
  ext t
  simp only [mem_image,mem_Ioi,mem_Ioo]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [div_eq_mul_inv,←exp_neg]
    exact ⟨by positivity,mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg hu)) hT⟩
  rintro ⟨ht,h⟩
  refine ⟨log (T/t),?_,?_⟩
  · rw [lt_log_iff_exp_lt (by positivity),lt_div_iff₀ ht,mul_comm]
    exact (lt_div_iff₀ (exp_pos _)).mp h
  rw [exp_neg,exp_log (by positivity)]
  field_simp

theorem log_power_test {T : ℝ} (hT : 0 < T) (d p : ℝ) :
    IntegrableOn (logPower T d p) (Ioc 0 (T/exp 1)) ↔ 0 < d ∨ d = 0 ∧ p < -1 := by
  have he (u : ℝ) (_ : u ∈ Ioi (1:ℝ)) :
      HasDerivWithinAt (fun v => T*exp (-v)) (-(T*exp (-u))) (Ioi 1) u := by
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_id' u).neg.exp.const_mul T using 1
    simp
  have hi : InjOn (fun u => T*exp (-u)) (Ioi (1:ℝ)) :=
    fun _ _ _ _ h => neg_injective (exp_injective (mul_left_cancel₀ hT.ne' h))
  have q := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi he hi (logPower T d p)
  have e : (fun u => |-(T*exp (-u))| • logPower T d p (T*exp (-u))) =
      fun u => T^d * pull d p u := by
    funext u
    rw [abs_neg,abs_of_pos (by positivity),smul_eq_mul,logPower,pull,
      show T/(T*exp (-u)) = exp u by rw [exp_neg];field_simp,log_exp,
      rpow_sub (by positivity : 0 < T*exp (-u)),rpow_one,mul_rpow hT.le (exp_pos _).le,
      ← exp_mul,show -u*d = -d*u by ring]
    field_simp
  rw [log_chart hT,e] at q
  rw [integrableOn_Ioc_iff_integrableOn_Ioo,q,←pull_test]
  constructor
  · intro h
    refine IntegrableOn.congr_fun (h.const_mul (T^d)⁻¹) (fun x _ => ?_) measurableSet_Ioi
    exact inv_mul_cancel_left₀ (rpow_pos_of_pos hT _).ne' _
  intro h
  exact h.const_mul _

end UV.RootVisits
