import UV.FermiLengthMoment

/-! Exact error for the radial continuum term in the boundary length
comparison. Uniform in a ≥ 0. -/
noncomputable section
open Set Real MeasureTheory
namespace UV.Length

def radial (a : ℝ) := ∫ x in Ioi a, (x^3 - a^2*x)*logTerm x

theorem eta_positive (p : ℕ) : 0 < eta (p+2) := by
  have h : 0 < ∫ x in Ioi (0:ℝ), x^p*logTerm x := by
    rw [integral_pos_iff_support_of_nonneg_ae _ (log_integrable p)]
    · rw [Measure.restrict_apply' measurableSet_Ioi,inter_eq_right.mpr
        (show Ioi 0 ⊆ Function.support (fun x : ℝ => x^p*logTerm x)
          from fun x hx => (mul_pos (pow_pos hx _) (log_pos x)).ne')]
      simp
    filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with x hx using
      (mul_pos (pow_pos hx _) (log_pos x)).le
  rw [fermi_moment] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem radial_difference {a : ℝ} (ha : 0 ≤ a) :
    radial a - (6*eta 5-a^2*eta 3) =
      ∫ x in Ioc (0:ℝ) a, (a^2*x-x^3)*logTerm x := by
  let f := fun x : ℝ => (x^3-a^2*x)*logTerm x
  have e : f = (fun x => x^3*logTerm x) - (fun x => a^2*(x^1*logTerm x)) := by
    funext
    simp only [f,Pi.sub_apply]
    ring
  have hi : IntegrableOn f (Ioi 0) := by
    rw [e]
    exact (log_integrable 3).sub ((log_integrable 1).const_mul (a^2))
  have h : (∫ x in Ioi (0:ℝ), f x) = 6*eta 5-a^2*eta 3 := by
    rw [e]
    simp only [Pi.sub_apply]
    rw [integral_sub (log_integrable 3) ((log_integrable 1).const_mul _),
      integral_const_mul,fermi_moment,fermi_moment]
    norm_num [Nat.factorial]
  rw [← h,← Ioc_union_Ioi_eq_Ioi ha,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi ha))]
  change (∫ x in Ioi a, f x) - _ = _
  rw [sub_add_eq_sub_sub_swap,sub_self,zero_sub,←integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  unfold f
  ring

theorem radial_error {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ radial a - (6*eta 5-a^2*eta 3) ∧
    radial a - (6*eta 5-a^2*eta 3) ≤ a^4*log 2/4 := by
  have h (x : ℝ) (hx : x ∈ Ioc (0:ℝ) a) : 0 ≤ a^2*x-x^3 := by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2 2) hx.1.le]
  rw [radial_difference ha]
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun x hx => mul_nonneg (h x hx) (log_pos x).le),?_⟩
  calc
    _ ≤ ∫ x in Ioc (0:ℝ) a, (a^2*x-x^3)*log 2 := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc (fun x hx =>
        mul_le_mul_of_nonneg_left (log_le hx.1.le) (h x hx))
      · have c : Continuous logTerm := by
          exact (continuous_const.add (continuous_id.neg.rexp)).log
            (fun _ => ne_of_gt (by dsimp; positivity))
        exact (show Continuous (fun x => (a^2*x-x^3)*logTerm x) by fun_prop).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      exact (show Continuous (fun x => (a^2*x-x^3)*log 2) by fun_prop).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    _ = _ := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=a)
        (f:=fun x => a^2*x^2/2-x^4/4) (f':=fun x => a^2*x-x^3)
        (fun x _ => by
          convert ((((hasDerivAt_id' x).pow 2).const_mul (a^2)).div_const 2).sub
            (((hasDerivAt_id' x).pow 4).div_const 4) using 1
          norm_num
          ring) (by apply Continuous.intervalIntegrable; fun_prop)
      rw [integral_mul_const,←intervalIntegral.integral_of_le ha,hi]
      ring

end UV.Length
