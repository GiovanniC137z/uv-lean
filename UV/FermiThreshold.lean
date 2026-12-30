import UV.FermiThresholdTest

/-! Exact normalizability criterion for the full four-torus determinant
with a sewn boundary length, including the massless endpoint. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace UV.Length

theorem critical_massless {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (θ p : ℝ) :
    IntegrableOn (prepared h c 0 4 (c4 h) θ p) (Ioi 0) ↔ -1 < p := by
  let K := c + windingConstant h
  let X := exponent h c 0 4 (c4 h) θ
  have e (l : ℝ) (hl : l ∈ Ioo (0:ℝ) 1) : -K ≤ X l ∧ X l ≤ K := by
    have hw := abs_le.mp (zero_mass_expansion hh hl.1 θ)
    have F := mul_le_of_le_one_left (winding_nonnegative hh) hl.2.le
    have G := mul_le_of_le_one_right hc.le hl.2.le
    unfold X exponent K
    rw [show (4:ℝ)=↑(4:ℕ) by norm_num,rpow_natCast]
    constructor <;> linarith [mul_pos hc hl.1]
  constructor
  · intro hi
    apply (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp
    refine ((hi.mono_set Ioo_subset_Ioi_self).const_mul (exp K)).mono'
      (measurable_id.pow_const p).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with l hl
    rw [norm_of_nonneg (rpow_nonneg hl.1.le p),prepared,mul_left_comm,←exp_add]
    exact le_mul_of_one_le_right (rpow_nonneg hl.1.le _)
      (one_le_exp_iff.mpr (by change 0 ≤ K+X l; linarith [(e l hl).1]))
  intro hp
  rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine IntegrableOn.union ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr ?_)
    (prepared_tail hh hc (leading_pos hh) zero_lt_one _ _ _ _)
  refine (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hp).mul_const (exp K)).mono'
    ((prepared_meas hh _ _ _ _ _ _).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with l hl
  rw [prepared,norm_of_nonneg (mul_nonneg (rpow_nonneg hl.1.le _) (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (e l hl).2) (rpow_nonneg hl.1.le _)

theorem preparation_iff {h c m s b : ℝ} (hh : 0 < h) (hc : 0 < c) (hm : 0 ≤ m)
    (hb : 0 < b) (θ p : ℝ) :
    IntegrableOn (prepared h c m s b θ p) (Ioi 0) ↔
    4 < s ∨ s = 4 ∧ (c4 h < b ∨ b = c4 h ∧ (0 < m ∨ -1 < p)) := by
  rcases lt_trichotomy s 4 with lt|eq|gt
  · have hN := positive_limit (by norm_num : (0:ℝ) < 4) (leading_pos hh) p
      (low_limit hh hm lt c b θ)
    exact iff_of_false hN (by simp [lt.ne,not_lt_of_ge lt.le])
  · subst s
    simp only [lt_self_iff_false,false_or,true_and]
    rcases lt_trichotomy b (c4 h) with lt|eq|gt
    · have hN := positive_limit (by norm_num : (0:ℝ)<4) (sub_pos.mpr lt) p
        (four_limit hh hm c b θ)
      exact iff_of_false hN (by simp [lt.ne,not_lt_of_ge lt.le])
    · subst b
      rcases hm.eq_or_lt with hz|hp
      · subst m
        simpa using critical_massless hh hc θ p
      exact iff_of_true (negative_limit hh hc hb (by norm_num : (0:ℝ)<2)
        (neg_neg_of_pos (mass_pos hh hp)) p (next_limit hh hp.le c θ)) (.inr ⟨rfl,.inl hp⟩)
    exact iff_of_true (negative_limit hh hc hb (by norm_num : (0:ℝ)<4)
      (sub_neg.mpr gt) p (four_limit hh hm c b θ)) (.inl gt)
  exact iff_of_true (negative_limit hh hc hb (by linarith : 0 < s) (neg_neg_of_pos hb) p
    (high_limit hh hm gt c b θ)) (.inl gt)

theorem critical_inverse_moments {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (θ u : ℝ) :
    IntegrableOn (prepared h c 0 4 (c4 h) θ (-(1/2)-u)) (Ioi 0) ↔ u < 1/2 := by
  rw [critical_massless hh hc]
  constructor <;> intro hu <;> linarith

end UV.Length
