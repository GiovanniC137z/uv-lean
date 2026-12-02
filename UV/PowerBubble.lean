import UV.PowerWardSplit
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The actual massive two-line power-kernel bubble converges for every
positive real exponent, including the range excluded by the selected-line
sufficient criterion. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace

namespace UV

def massivePowerLine (ν m : ℝ) (q : LoopMomentum) : ℝ :=
  powerProfile 1 ν (‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2)

def massivePowerBubbleIntegrand (ν m₁ m₂ : ℝ) (P q : LoopMomentum) : ℝ :=
  massivePowerLine ν m₁ q * massivePowerLine ν m₂ (q + P)

theorem massivePowerLine_nonneg (ν m : ℝ) (q : LoopMomentum) :
    0 ≤ massivePowerLine ν m q := by unfold massivePowerLine powerProfile; positivity

theorem massivePowerLine_measurable (ν m : ℝ) : Measurable (massivePowerLine ν m) := by
  unfold massivePowerLine powerProfile
  fun_prop

theorem massivePowerLine_bound {ν m : ℝ} (hm : 0 < m) (q : LoopMomentum) :
    massivePowerLine ν m q ≤ (1 + (m ^ 2)⁻¹) * (1 + ‖q‖ ^ 2) ^ (-(ν+1)) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hd : 0 < ‖q‖ ^ 2 + m ^ 2 := by positivity
  have hb : 0 < 1 + ‖q‖ ^ 2 := by positivity
  have hrat : 1 / (‖q‖ ^ 2 + m ^ 2) ≤ (1 + (m ^ 2)⁻¹) / (1 + ‖q‖ ^ 2) := by
    apply (div_le_div_iff₀ hd hb).mpr
    have hh : 0 ≤ ‖q‖ ^ 2 * (m ^ 2)⁻¹ := by positivity
    nlinarith [inv_mul_cancel₀ hm2.ne']
  have he : (1 + ‖q‖ ^ 2) ^ (-(ν+1)) =
      (1 + ‖q‖ ^ 2) ^ (-ν) / (1 + ‖q‖ ^ 2) := by
    rw [show -(ν+1) = -ν + -1 by ring, Real.rpow_add hb, Real.rpow_neg_one, div_eq_mul_inv]
  rw [he]
  have h := mul_le_mul_of_nonneg_left hrat (Real.rpow_nonneg hb.le (-ν))
  simpa only [massivePowerLine, powerProfile, one_pow, one_mul, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using h

theorem massivePowerLine_shift_bound {ν m : ℝ} (hν : 0 ≤ ν) (hm : 0 < m)
    (P q : LoopMomentum) :
    massivePowerLine ν m (q+P) ≤
      ((1+(m^2)⁻¹) / powerWardShiftConstant 1 (ν+1) P) *
        (1+‖q‖^2)^(-(ν+1)) := by
  have hc := powerWardShiftConstant_pos 1 (ν+1) P
  have hs := powerProfile_shift_lower (a := 1) (show 0 ≤ ν+1 by linarith) P (q+P)
  simp only [add_sub_cancel_right, powerProfile, one_pow, one_mul] at hs
  have hsu : (1+‖q+P‖^2)^(-(ν+1)) ≤
      (1+‖q‖^2)^(-(ν+1)) / powerWardShiftConstant 1 (ν+1) P := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hs
  have hb := mul_le_mul_of_nonneg_left hsu (show 0 ≤ 1+(m^2)⁻¹ by positivity)
  exact (massivePowerLine_bound hm (q+P)).trans (hb.trans_eq (by ring))

theorem massivePowerBubble_bound {ν m₁ m₂ : ℝ} (hν : 0 ≤ ν)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (P q : LoopMomentum) :
    massivePowerBubbleIntegrand ν m₁ m₂ P q ≤
      ((1+(m₁^2)⁻¹)*(1+(m₂^2)⁻¹) / powerWardShiftConstant 1 (ν+1) P) *
        (1+‖q‖^2)^(-(2*ν+2)) := by
  have h := mul_le_mul (massivePowerLine_bound hm₁ q)
    (massivePowerLine_shift_bound hν hm₂ P q)
    (massivePowerLine_nonneg ν m₂ (q+P))
    (by positivity : 0 ≤ (1+(m₁^2)⁻¹)*(1+‖q‖^2)^(-(ν+1)))
  have he : (1+‖q‖^2)^(-(2*ν+2)) =
      (1+‖q‖^2)^(-(ν+1)) * (1+‖q‖^2)^(-(ν+1)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [he]
  exact h.trans_eq (by ring)

theorem massivePowerBubble_integrable {ν m₁ m₂ : ℝ} (hν : 0 < ν)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (P : LoopMomentum) :
    Integrable (massivePowerBubbleIntegrand ν m₁ m₂ P) := by
  have hi := integrable_rpow_neg_one_add_norm_sq (E := LoopMomentum) (μ := volume)
    (r := 4*ν+4) (by simpa only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
      using (show (4 : ℝ) < 4*ν+4 by linarith))
  have he : -(4*ν+4)/2 = -(2*ν+2) := by ring
  rw [he] at hi
  apply (hi.const_mul
    ((1+(m₁^2)⁻¹)*(1+(m₂^2)⁻¹) / powerWardShiftConstant 1 (ν+1) P)).mono'
  · apply Measurable.aestronglyMeasurable
    exact (massivePowerLine_measurable ν m₁).mul
      ((massivePowerLine_measurable ν m₂).comp (by fun_prop))
  · filter_upwards with q
    change ‖massivePowerLine ν m₁ q * massivePowerLine ν m₂ (q+P)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (massivePowerLine_nonneg ν m₁ q)
      (massivePowerLine_nonneg ν m₂ (q+P)))]
    exact massivePowerBubble_bound hν.le hm₁ hm₂ P q

theorem massivePowerBubble_radial_exponent {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun r : ℝ => r ^ (-1-4*ν)) (Ioi 1) :=
  (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)

theorem massivePowerLine_lower {ν m : ℝ} (hm : 0 < m) (q : LoopMomentum) :
    (1 / (1+m^2)) * (1+‖q‖^2)^(-(ν+1)) ≤ massivePowerLine ν m q := by
  have hd : 0 < ‖q‖^2+m^2 := by positivity
  have hb : 0 < 1+‖q‖^2 := by positivity
  have hrat : 1 / ((1+m^2)*(1+‖q‖^2)) ≤ 1 / (‖q‖^2+m^2) := by
    apply one_div_le_one_div_of_le hd
    nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg ‖q‖)]
  have he : (1+‖q‖^2)^(-(ν+1)) = (1+‖q‖^2)^(-ν) / (1+‖q‖^2) := by
    rw [show -(ν+1) = -ν + -1 by ring, Real.rpow_add hb,
      Real.rpow_neg_one, div_eq_mul_inv]
  rw [he]
  have h := mul_le_mul_of_nonneg_left hrat (Real.rpow_nonneg hb.le (-ν))
  simpa only [massivePowerLine, powerProfile, one_pow, one_mul, div_eq_mul_inv,
    mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using h

theorem massivePowerBubble_lower {ν m₁ m₂ : ℝ} (hν : 0 ≤ ν)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (P q : LoopMomentum) :
    (powerWardShiftConstant 1 (ν+1) (-P) / ((1+m₁^2)*(1+m₂^2))) *
      (1+‖q‖^2)^(-(2*ν+2)) ≤ massivePowerBubbleIntegrand ν m₁ m₂ P q := by
  have hs := powerProfile_shift_lower (a := 1) (show 0 ≤ ν+1 by linarith) (-P) q
  simp only [sub_neg_eq_add, powerProfile, one_pow, one_mul] at hs
  have h2 := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/(1+m₂^2))).trans
    (massivePowerLine_lower hm₂ (q+P))
  have hc := powerWardShiftConstant_pos 1 (ν+1) (-P)
  have h := mul_le_mul (massivePowerLine_lower hm₁ q) h2
    (by positivity : 0 ≤ (1/(1+m₂^2)) *
      (powerWardShiftConstant 1 (ν+1) (-P)*(1+‖q‖^2)^(-(ν+1))))
    (massivePowerLine_nonneg ν m₁ q)
  have he : (1+‖q‖^2)^(-(2*ν+2)) =
      (1+‖q‖^2)^(-(ν+1)) * (1+‖q‖^2)^(-(ν+1)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [he]
  convert h using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Two-sided radial comparison, uniform in every unit direction. It
includes the four-dimensional polar Jacobian r^3. -/
theorem massivePowerBubble_radial_comparison {ν m₁ m₂ : ℝ} (hν : 0 < ν)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (P : LoopMomentum) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : LoopMomentum, ‖n‖=1 → ∀ r : ℝ, 1 ≤ r →
      c*r^(-1-4*ν) ≤ r^3*massivePowerBubbleIntegrand ν m₁ m₂ P (r • n) ∧
      r^3*massivePowerBubbleIntegrand ν m₁ m₂ P (r • n) ≤ C*r^(-1-4*ν) := by
  let c₀ := powerWardShiftConstant 1 (ν+1) (-P) / ((1+m₁^2)*(1+m₂^2))
  let C := ((1+(m₁^2)⁻¹)*(1+(m₂^2)⁻¹) / powerWardShiftConstant 1 (ν+1) P)
  have hc₀ : 0 < c₀ := div_pos (powerWardShiftConstant_pos _ _ _) (by positivity)
  have hC : 0 < C := div_pos (by positivity) (powerWardShiftConstant_pos _ _ _)
  refine ⟨c₀*2^(-(2*ν+2)), C, mul_pos hc₀ (by positivity), hC, ?_⟩
  intro n hn r hr
  have hr0 : 0 < r := by linarith
  have hr2 : 1 ≤ r^2 := by nlinarith
  have hn' : ‖r • n‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hn, mul_one]
  have hu := massivePowerBubble_bound hν.le hm₁ hm₂ P (r • n)
  have hl := massivePowerBubble_lower hν.le hm₁ hm₂ P (r • n)
  rw [hn'] at hu hl
  have hu' : (1+r^2)^(-(2*ν+2)) ≤ r^(-(4*ν+4)) := by
    have h := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr0)
      (show r^2 ≤ 1+r^2 by linarith) (by linarith : -(2*ν+2) ≤ 0)
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le] at h
    norm_num only [Nat.cast_ofNat] at h
    rw [show (2 : ℝ)*(-(2*ν+2)) = -(4*ν+4) by ring] at h
    simpa only [Real.rpow_two] using h
  have hl' : 2^(-(2*ν+2))*r^(-(4*ν+4)) ≤ (1+r^2)^(-(2*ν+2)) := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+r^2)
      (show 1+r^2 ≤ 2*r^2 by linarith) (by linarith : -(2*ν+2) ≤ 0)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg r),
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le] at h
    norm_num only [Nat.cast_ofNat] at h
    rw [show (2 : ℝ)*(-(2*ν+2)) = -(4*ν+4) by ring] at h
    simpa only [Real.rpow_two] using h
  have hp : r^3*r^(-(4*ν+4)) = r^(-1-4*ν) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr0]
    congr 1
    norm_num
    ring
  constructor
  · have hh := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hl' hc₀.le).trans hl) (pow_nonneg hr0.le 3)
    calc
      _ = r^3*(c₀*(2^(-(2*ν+2))*r^(-(4*ν+4)))) := by rw [← hp]; ring
      _ ≤ _ := hh
  · have hh := mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left hu' hC.le)) (pow_nonneg hr0.le 3)
    calc
      _ ≤ r^3*(C*r^(-(4*ν+4))) := hh
      _ = _ := by rw [← hp]; ring

end UV
