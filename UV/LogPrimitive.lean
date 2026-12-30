import UV.LogSurplus

/-! The conformal time of a logarithmically corrected cusp. One integration by parts with real exponent and a second one bounding the remainder. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



variable {β : ℝ}
def step (β r : ℝ) := ell r^β / r^3
def ant (β r : ℝ) := ell r^β / r^2
def duration (β r a : ℝ) := ∫ t in r..a,step β t

theorem ell_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0<ell x := neg_pos.mpr (log_neg hx.1 hx.2)

theorem ant_derivative (β : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (ant β) (-(2*step β x+β*step (β-1) x)) x := by
  have h : HasDerivAt ell (-(x⁻¹)) x := (hasDerivAt_log hx.1.ne').neg
  have hp := ell_pos hx
  have hq := hx.1
  convert (h.rpow_const (p:=β) (Or.inl hp.ne')).div ((hasDerivAt_id' x).pow 2) (by simp only [Pi.pow_apply];positivity) using 1
  simp only [step,Pi.pow_apply, rpow_sub_one hp.ne']
  field_simp
  ring

theorem step_pos (β : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : 0<step β x :=
  div_pos (rpow_pos_of_pos (ell_pos hx) _) (pow_pos hx.1 _)

theorem ant_pos (β : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : 0<ant β x :=
  div_pos (rpow_pos_of_pos (ell_pos hx) _) (pow_pos hx.1 _)

theorem step_integrable (β : ℝ) (hr : 0<r) (hra : r≤a) (ha : a<1) :
    IntervalIntegrable (step β) volume r a := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hra]
  intro x hx
  have h : x∈Ioo (0:ℝ) 1 := ⟨hr.trans_le hx.1,hx.2.trans_lt ha⟩
  have he := ell_pos h
  exact (((Real.continuousAt_log h.1.ne').neg.rpow_const (p:=β) (Or.inl he.ne')).div
    (continuousAt_id.pow 3) (by have := h.1; positivity)).continuousWithinAt

theorem primitive (β : ℝ) (hr : 0<r) (hra : r≤a) (ha : a<1) :
    ant β r - ant β a = 2*duration β r a + β*duration (β-1) r a := by
  have h := step_integrable β hr hra ha
  have h' := step_integrable (β-1) hr hra ha
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := ant β) (f' := fun x => -(2*step β x+β*step (β-1) x)) (a:=r) (b:=a)
    (fun x hx => by
      rw [uIcc_of_le hra] at hx
      exact ant_derivative β ⟨hr.trans_le hx.1,hx.2.trans_lt ha⟩)
    (((h.const_mul 2).add (h'.const_mul β)).neg)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add (h.const_mul 2) (h'.const_mul β),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  unfold duration
  linarith

theorem duration_bounds (hb : 1<β) (hr : 0<r) (hra : r≤a) (ha : a<1) :
    ant β r - ant β a - β/2*ant (β-1) r ≤ 2*duration β r a ∧
    2*duration β r a ≤ ant β r := by
  have ap := hr.trans_le hra
  have hp (q : ℝ) : 0≤duration q r a :=
    intervalIntegral.integral_nonneg hra fun x hx =>
      (step_pos q ⟨hr.trans_le hx.1,hx.2.trans_lt ha⟩).le
  have hb0 := zero_lt_one.trans hb
  have he := primitive β hr hra ha
  have hd : 2*duration (β-1) r a ≤ ant (β-1) r := by
    linarith only [primitive (β-1) hr hra ha,ant_pos (β-1) ⟨ap,ha⟩,
      mul_nonneg (sub_nonneg.mpr hb.le) (hp (β-1-1))]
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left hd hb0.le]
  linarith only [he,ant_pos β ⟨ap,ha⟩,mul_nonneg hb0.le (hp (β-1))]

end UV.LogProfile
