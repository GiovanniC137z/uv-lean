import UV.FermiAngleLaw

/-! An integrable majorant for both derivatives after the critical
cancellation. The estimate holds for every real angle. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace UV.Length

theorem envelope_mul {c a K p l : ℝ} (q : ℝ) (hl : 0 < l) :
    envelope c a K p l * l^q = envelope c a K (p+q) l := by
  unfold envelope
  rw [rpow_add hl]
  ring

theorem law_int_power {h c m d : ℝ} (hh : 0 < h) (hc : 0 < c) (hm : 0 < m) (hd : d ≤ 1)
    (θ q : ℝ) : IntegrableOn (fun l => law h c m d θ l*l^q) (Ioi 0) := by
  refine (integrable_envelope hc (margin_pos hh hm) (growth h m) (-(1/2)+q)).mono' ?_ ?_
  · unfold law logWeight
    have h₁ := (measurable_log hh m θ).const_mul d
    have h₂ : AEStronglyMeasurable (fun l => -c*l-c4 h*(2-cos θ)/l^4)
        (volume.restrict (Ioi 0)) := by apply Measurable.aestronglyMeasurable; fun_prop
    exact ((measurable_id.pow_const _).aestronglyMeasurable.mul
      (continuous_exp.comp_aestronglyMeasurable (h₂.add h₁))).mul (measurable_id.pow_const _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  rw [norm_of_nonneg (mul_nonneg (law_positive _ _ _ _ _ hl).le (rpow_nonneg (le_of_lt hl) _)),
    ← envelope_mul _ hl]
  exact mul_le_mul_of_nonneg_right (law_bound hh hl hm hd c θ) (rpow_nonneg (le_of_lt hl) _)

theorem law_int {h c m d : ℝ} (hh : 0 < h) (hc : 0 < c) (hm : 0 < m) (hd : d ≤ 1)
    (θ : ℝ) : IntegrableOn (law h c m d θ) (Ioi 0) := by
  simpa only [rpow_zero,mul_one] using law_int_power hh hc hm hd θ 0

def allowance (h c m l : ℝ) :=
  envelope c (margin h m) (growth h m) (-(1/2)) l *
    (2+4*((c4 h/l^4)^2+(l*angleBound h m)^2))

theorem allowance_int {h c m : ℝ} (hh : 0 < h) (hc : 0 < c) (hm : 0 < m) :
    IntegrableOn (allowance h c m) (Ioi 0) := by
  have H (q : ℝ) := integrable_envelope hc (margin_pos hh hm) (growth h m) (-(1/2)+q)
  refine (((H 0).mul_const 2).add
    ((((H (-↑(8:ℕ))).mul_const (c4 h^2)).add ((H ↑(2:ℕ)).mul_const (angleBound h m^2))).mul_const
      4)).congr ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  have hl' : 0 < l := hl
  simp only [Pi.add_apply,allowance,← envelope_mul _ hl',rpow_neg hl'.le,rpow_zero,rpow_natCast]
  ring

private theorem quadratic {x y a b : ℝ} (hx : ‖x‖ ≤ a+b) (hy : ‖y‖ ≤ a+b) :
    ‖x‖ ≤ 2+4*(a^2+b^2) ∧ ‖x^2+y‖ ≤ 2+4*(a^2+b^2) := by
  have e := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h := norm_add_le (x^2) y
  rw [norm_pow] at h
  constructor <;> nlinarith [sq_nonneg (a+b-1),sq_nonneg (a-b)]

theorem derivative_bound {h l m d : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 < m)
    (hd : d ∈ Icc (0:ℝ) 1) (c θ : ℝ) :
    ‖first h c m d θ l‖ ≤ allowance h c m l ∧
    ‖second h c m d θ l‖ ≤ allowance h c m l := by
  have b := score_bound hh hl hm hd θ
  have e := quadratic b.1 b.2
  unfold first second allowance
  rw [norm_mul,norm_mul,norm_of_nonneg (law_positive _ _ _ _ _ hl).le]
  exact ⟨mul_le_mul (law_bound hh hl hm hd.2 c θ) e.1 (norm_nonneg _) (envelope_pos _ _ _ _ hl).le,
    mul_le_mul (law_bound hh hl hm hd.2 c θ) e.2 (norm_nonneg _) (envelope_pos _ _ _ _ hl).le⟩

end UV.Length
