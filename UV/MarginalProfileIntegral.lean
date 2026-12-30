import UV.MarginalNoMark

/-! The one-dimensional profile test for arbitrary orders m ≥ 0. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace UV.Marginal

def scale (n : ℕ) (m R : ℝ) := if m = 0 then L R^(n+1) else R^m*L R^n

theorem scale_pos (n : ℕ) (m : ℝ) {R : ℝ} (hr : 0 < R) : 0 < scale n m R := by
  have h := log_pos R
  unfold scale;split <;> positivity

theorem no_mark_tail {R : ℝ} (hr : 0 < R) (n : ℕ) :
    IntegrableOn (weighted n 0 R) (Ioi R) ∧
    (∫ x in Ioi R, weighted n 0 R x) ≤ upper n 1*(L R^n) := by
  obtain ⟨h,u⟩ := positive_upper zero_lt_one hr n
  have i : IntegrableOn (fun x => 1/R * weighted n 1 R x) (Ioi 0) := h.const_mul (1/R)
  have sub := Ioi_subset_Ioi hr.le
  have hi := i.mono_set sub
  have v : ∀ᵐ x ∂volume.restrict (Ioi R), ‖weighted n 0 R x‖ ≤ 1/R * weighted n 1 R x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have t : 0 < x := hr.trans hx
    rw [norm_of_nonneg (weighted_pos _ _ _ t).le,weighted,weighted,abs_of_pos t,rpow_zero,
      rpow_one,←mul_assoc,←mul_assoc,one_div,inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((one_le_div hr).mpr (le_of_lt hx)) (exp_pos _).le) (profile_pos _ _).le
  have j := hi.mono' (weighted_meas _ _ _).aestronglyMeasurable v
  refine ⟨j,(integral_mono_ae j hi (v.mono fun x hx => (le_abs_self _).trans hx)).trans ?_⟩
  refine (setIntegral_mono_set i
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      mul_nonneg (by positivity : 0 ≤ 1/R) (weighted_pos _ _ _ hx).le)
    (.of_forall sub)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1/R)).trans_eq ?_
  rw [rpow_one];field_simp

theorem profile_half_integral (n : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (weighted n m R) (Ioi 0) ∧
      a * scale n m R ≤ (∫ x in Ioi (0:ℝ), weighted n m R x) ∧
      (∫ x in Ioi (0:ℝ), weighted n m R x) ≤ b * scale n m R := by
  rcases hm.eq_or_lt with e|e
  · subst m
    have h := upper_pos n zero_lt_one
    refine ⟨exp (-1)/(((n:ℝ)+1)*2^(n+1)),1+2*upper n 1,by positivity,by positivity,?_⟩
    intro R hr
    have hr0 := zero_lt_one.trans_le hr
    obtain ⟨i,u⟩ := no_mark_center hr0 n
    obtain ⟨j,v⟩ := no_mark_tail hr0 n
    rw [scale,if_pos rfl,←Ioc_union_Ioi_eq_Ioi hr0.le,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi i j]
    have hv : 0 ≤ (∫ x in Ioi R, weighted n 0 R x) :=
      integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        (weighted_pos _ _ _ (hr0.trans hx)).le)
    have b := mul_le_mul_of_nonneg_left (log_ge R)
      (mul_nonneg h.le (pow_nonneg (log_pos R).le n))
    refine ⟨i.union j,(no_mark_lower hr n).trans (le_add_of_nonneg_right hv),?_⟩
    rw [pow_succ] at u ⊢
    linarith
  refine ⟨lower n m,upper n m,lower_pos _ _,upper_pos _ e,?_⟩
  intro R hr
  have h := positive_upper e (zero_lt_one.trans_le hr) n
  rw [scale,if_neg e.ne']
  exact ⟨h.1,positive_lower e hr n,h.2⟩

theorem profile_full_integral (n : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ R : ℝ, 1 ≤ R →
      Integrable (weighted n m R) ∧
      a * scale n m R ≤ (∫ x, weighted n m R x) ∧
      (∫ x, weighted n m R x) ≤ b * scale n m R := by
  obtain ⟨a,b,ha,hb,e⟩ := profile_half_integral n hm
  refine ⟨2*a,2*b,by positivity,by positivity,?_⟩
  intro R hr
  have h := integral_comp_abs (f:=weighted n m R)
  simp_rw [weighted_symm] at h
  obtain ⟨_,l,u⟩ := e R hr
  have he : 0 < ∫ x, weighted n m R x := h.symm ▸ mul_pos (by norm_num)
    ((mul_pos ha (scale_pos n m (zero_lt_one.trans_le hr))).trans_le l)
  exact ⟨by by_contra hI; exact he.ne' (integral_undef hI),by linarith,by linarith⟩

end UV.Marginal
