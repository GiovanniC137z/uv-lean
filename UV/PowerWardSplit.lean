import UV.PowerProfileQED
import UV.WardLocalIntegrability
import UV.RadialAveraging
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The power-profile example has an integrable original tensor but
nonintegrable individual Ward split terms throughout 1/2 < beta <= 3/4. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology BigOperators

namespace UV

theorem euclidean_four_norm_le_sum_abs (k : DiracMomentum) :
    ‖k‖ ≤ ∑ i : Fin 4, |k i| := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)

theorem radial_coordinate_integrable_implies_norm_integrable
    {g : ℝ → ℝ} (hg : Measurable g) (ν : Fin 4)
    (hi : Integrable (fun k : DiracMomentum => k ν * g ‖k‖)) :
    Integrable (fun k : DiracMomentum => ‖k‖ * g ‖k‖) := by
  have hc (μ : Fin 4) : Integrable (fun k : DiracMomentum => k μ * g ‖k‖) := by
    let R := radialCoordinateSwap ν μ
    have hr := (R.measurePreserving.integrable_comp_emb
      R.toHomeomorph.measurableEmbedding (g := fun k : DiracMomentum => k ν * g ‖k‖)).mpr hi
    apply hr.congr
    filter_upwards with k
    simp only [Function.comp_apply]
    rw [R.norm_map]
    dsimp only [R]
    rw [radialCoordinateSwap_apply, Equiv.swap_apply_left]
  have hs := integrable_finset_sum Finset.univ (fun μ _ => (hc μ).norm)
  apply hs.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards with k
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg k)]
  have hb := mul_le_mul_of_nonneg_right (euclidean_four_norm_le_sum_abs k) (abs_nonneg (g ‖k‖))
  simpa only [Finset.sum_mul] using hb

theorem bareWardCutoff_zero_integrable_implies_radial
    {F : ℝ → ℝ} (hF : Measurable F) (m : ℝ) (ν : Fin 4)
    (hi : Integrable (bareWardCutoffTerm F m 0 ν)) :
    IntegrableOn (fun r : ℝ => r ^ 4 * F (r ^ 2) ^ 2 / (r ^ 2 + m ^ 2)) (Ioi 0) := by
  have hc : Integrable (fun k : DiracMomentum => k ν * (F (‖k‖ ^ 2) ^ 2 / (‖k‖ ^ 2 + m ^ 2))) := by
    apply (hi.re.const_mul (1 / 4 : ℝ)).congr
    filter_upwards with k
    change (1 / 4 : ℝ) * (bareWardCutoffTerm F m 0 ν k).re = _
    simp only [bareWardCutoffTerm, sub_zero, bareWardLine_trace, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  have hr := radial_coordinate_integrable_implies_norm_integrable
    (g := fun r => F (r ^ 2) ^ 2 / (r ^ 2 + m ^ 2)) (by fun_prop) ν hc
  have hh := (integrable_fun_norm_addHaar (E := DiracMomentum) volume
    (f := fun r : ℝ => r * (F (r ^ 2) ^ 2 / (r ^ 2 + m ^ 2)))).mp hr
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul] at hh
  apply hh.congr
  filter_upwards with r
  ring

theorem powerProfile_split_radial_lower {a β r : ℝ} (hβ : 0 ≤ β) (hr : 1 < r) (m : ℝ) :
    ((1 + a ^ 2) ^ (-(2 * β)) / (1 + m ^ 2)) * r ^ (2 - 4 * β) ≤
      r ^ 4 * powerProfile a β (r ^ 2) ^ 2 / (r ^ 2 + m ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hbase : 0 < 1 + a ^ 2 * r ^ 2 := by positivity
  have hB : 0 < 1 + a ^ 2 := by positivity
  have hden : 0 < r ^ 2 + m ^ 2 := by positivity
  have hM : 0 < 1 + m ^ 2 := by positivity
  have hpow : (1 + a ^ 2) ^ (-(2 * β)) * r ^ (-(4 * β)) ≤
      powerProfile a β (r ^ 2) ^ 2 := by
    rw [powerProfile_square (sq_nonneg _)]
    have h := Real.rpow_le_rpow_of_nonpos hbase
      (show 1 + a ^ 2 * r ^ 2 ≤ (1 + a ^ 2) * r ^ 2 by nlinarith)
      (by linarith : -(2 * β) ≤ 0)
    rw [Real.mul_rpow hB.le (sq_nonneg r)] at h
    have he : (r ^ 2) ^ (-(2 * β)) = r ^ (-(4 * β)) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
      congr 1
      norm_num
      ring
    rwa [he] at h
  have hrat : r ^ 2 / (1 + m ^ 2) ≤ r ^ 4 / (r ^ 2 + m ^ 2) := by
    apply (div_le_div_iff₀ hM hden).mpr
    have hx := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hr2)
    have hxx := mul_nonneg (sq_nonneg r) hx
    nlinarith
  have he : r ^ (2 - 4 * β) = r ^ 2 * r ^ (-(4 * β)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
    congr 1
  rw [he]
  have hb := mul_le_mul hrat hpow
    (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hr0.le _))
    (div_nonneg (pow_nonneg hr0.le _) hden.le)
  convert hb using 1 <;> ring

theorem powerProfile_split_zero_not_integrable
    {a β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ (3 : ℝ) / 4) (m : ℝ) (ν : Fin 4) :
    ¬ Integrable (bareWardCutoffTerm (powerProfile a β) m 0 ν) := by
  intro hi
  have hF : Measurable (powerProfile a β) := by unfold powerProfile; fun_prop
  have hr := (bareWardCutoff_zero_integrable_implies_radial hF m ν hi).mono_set
    (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  let C := (1 + a ^ 2) ^ (-(2 * β)) / (1 + m ^ 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hp : IntegrableOn (fun r : ℝ => r ^ (2 - 4 * β)) (Ioi 1) := by
    apply (hr.const_mul C⁻¹).mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 1 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0 _)]
    have hb := powerProfile_split_radial_lower (a := a) hβ hr m
    change C * r ^ (2 - 4 * β) ≤ _ at hb
    have hx := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hC.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] using hx
  have hbad := (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hp
  linarith

def powerWardShiftConstant (a β : ℝ) (Q : DiracMomentum) : ℝ :=
  (2 + 2 * a ^ 2 * ‖Q‖ ^ 2) ^ (-β)

theorem powerWardShiftConstant_pos (a β : ℝ) (Q : DiracMomentum) :
    0 < powerWardShiftConstant a β Q := by unfold powerWardShiftConstant; positivity

theorem powerProfile_shift_lower {a β : ℝ} (hβ : 0 ≤ β) (Q k : DiracMomentum) :
    powerWardShiftConstant a β Q * powerProfile a β (‖k‖ ^ 2) ≤
      powerProfile a β (‖k - Q‖ ^ 2) := by
  have hn := norm_sub_le k Q
  have hk := norm_nonneg k
  have hq := norm_nonneg Q
  have hsub : ‖k - Q‖ ^ 2 ≤ 2 * ‖k‖ ^ 2 + 2 * ‖Q‖ ^ 2 := by
    nlinarith [norm_nonneg (k - Q), sq_nonneg (‖k‖ - ‖Q‖)]
  have hh := mul_le_mul_of_nonneg_left hsub (sq_nonneg a)
  have hcross : 0 ≤ 2 * a ^ 2 * ‖Q‖ ^ 2 * (a ^ 2 * ‖k‖ ^ 2) := by positivity
  have hbase : 1 + a ^ 2 * ‖k - Q‖ ^ 2 ≤
      (2 + 2 * a ^ 2 * ‖Q‖ ^ 2) * (1 + a ^ 2 * ‖k‖ ^ 2) := by nlinarith
  have hb := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < 1 + a ^ 2 * ‖k - Q‖ ^ 2) hbase (neg_nonpos.mpr hβ)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hb
  exact hb

theorem powerProfile_cutoff_norm_lower {a β : ℝ} (hβ : 0 ≤ β)
    (m : ℝ) (Q k : DiracMomentum) (ν : Fin 4) :
    powerWardShiftConstant a β Q * ‖bareWardCutoffTerm (powerProfile a β) m 0 ν k‖ ≤
      ‖bareWardCutoffTerm (powerProfile a β) m Q ν k‖ := by
  have hF (u : ℝ) (hu : 0 ≤ u) : 0 ≤ powerProfile a β u := by unfold powerProfile; positivity
  simp only [bareWardCutoffTerm, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hF _ (sq_nonneg _))]
  have hb := mul_le_mul_of_nonneg_left (powerProfile_shift_lower (a := a) hβ Q k)
    (hF (‖k‖ ^ 2) (sq_nonneg ‖k‖))
  have ht := mul_le_mul_of_nonneg_right hb (norm_nonneg (Matrix.trace (bareWardLine m k ν)))
  nlinarith

theorem powerProfile_cutoff_not_integrable
    {a β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ (3 : ℝ) / 4)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) :
    ¬ Integrable (bareWardCutoffTerm (powerProfile a β) m Q ν) := by
  intro hi
  apply powerProfile_split_zero_not_integrable hβ hβ' m ν
  apply (hi.norm.const_mul (powerWardShiftConstant a β Q)⁻¹).mono'
  · apply (bareWardCutoffTerm_measurable (F := powerProfile a β) (by unfold powerProfile; fun_prop) m 0 ν).aestronglyMeasurable
  · filter_upwards with k
    have hC := powerWardShiftConstant_pos a β Q
    have hb := mul_le_mul_of_nonneg_left (powerProfile_cutoff_norm_lower (a := a) hβ m Q k ν)
      (inv_nonneg.mpr hC.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] using hb

/-- The original tensor and each of its individual contracted split terms
have the source's different integrability behavior, for every Q. -/
theorem powerProfile_original_integrable_split_not_integrable
    {a β : ℝ} (ha : 0 < a) (hβ : (1 : ℝ) / 2 < β) (hβ' : β ≤ (3 : ℝ) / 4)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) :
    (∀ μ, Integrable (bareWardTensor (powerProfile a β) m Q μ ν)) ∧
    ¬ Integrable (bareWardCutoffTerm (powerProfile a β) m Q ν) := by
  constructor
  · intro μ
    exact bareWardTensor_integrable_of_square (by unfold powerProfile; fun_prop)
      ((powerProfile_square_integrable_iff ha (by linarith)).mpr hβ) m Q μ ν
  · exact powerProfile_cutoff_not_integrable (by linarith) hβ' m Q ν

theorem powerProfile_first_split_not_integrable
    {a β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ (3 : ℝ) / 4)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) :
    ¬ Integrable (fun k : DiracMomentum =>
      ((powerProfile a β (‖k‖ ^ 2) * powerProfile a β (‖k + Q‖ ^ 2) : ℝ) : ℂ) *
        Matrix.trace (bareWardLine m k ν)) := by
  have h := powerProfile_cutoff_not_integrable (a := a) hβ hβ' m (-Q) ν
  change ¬ Integrable (fun k : DiracMomentum =>
    ((powerProfile a β (‖k‖ ^ 2) * powerProfile a β (‖k - -Q‖ ^ 2) : ℝ) : ℂ) *
      Matrix.trace (bareWardLine m k ν)) at h
  simpa only [sub_neg_eq_add] using h

theorem powerProfile_second_split_not_integrable
    {a β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ (3 : ℝ) / 4)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) :
    ¬ Integrable (fun k : DiracMomentum =>
      ((powerProfile a β (‖k‖ ^ 2) * powerProfile a β (‖k + Q‖ ^ 2) : ℝ) : ℂ) *
        Matrix.trace (bareWardLine m (k + Q) ν)) := by
  intro hi
  have hc : Integrable (fun k => bareWardCutoffTerm (powerProfile a β) m Q ν (k + Q)) := by
    apply hi.congr
    filter_upwards with k
    simp only [bareWardCutoffTerm, add_sub_cancel_right, Complex.ofReal_mul]
    ring
  exact powerProfile_cutoff_not_integrable (a := a) hβ hβ' m Q ν
    (((measurePreserving_add_right (volume : Measure DiracMomentum) Q).integrable_comp_emb
      (Homeomorph.addRight Q).measurableEmbedding
      (g := bareWardCutoffTerm (powerProfile a β) m Q ν)).mp hc)

theorem powerProfile_split_tail_exponents {β : ℝ}
    (hβ : (1 : ℝ) / 2 < β) (hβ' : β ≤ (3 : ℝ) / 4) :
    IntegrableOn (fun r : ℝ => r ^ (1 - 4 * β)) (Ioi 1) ∧
    ¬ IntegrableOn (fun r : ℝ => r ^ (2 - 4 * β)) (Ioi 1) := by
  constructor
  · exact (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)
  · intro hi
    have hh := (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hi
    linarith

end UV
