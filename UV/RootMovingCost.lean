import UV.RootMovingFactor
import UV.RootGaussianEvent

/-! A two-sided estimate with the exact logarithmic power. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.RootVisits

theorem model_pos {T t : ℝ} (ht : t ∈ Ioc 0 (T/exp 1)) (d p : ℝ) :
    0 < logPower T d p t :=
  mul_pos (rpow_pos_of_pos ht.1 _) (rpow_pos_of_pos (zero_lt_one.trans_le (log_one ht)) _)

theorem moving_cost {n : ℕ} (hn : 0 < n) {T β γ : ℝ}
    (hT : 0 < T) (hb : 0 < β) (hg : 0 ≤ γ) :
    let a := (n:ℝ)/2
    let f := logPower T (β-a) (a-1-γ)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Ioc 0 (T/exp 1),
        c*f t ≤ excursion n T β γ t ∧ excursion n T β γ t ≤ C*f t := by
  let a := (n:ℝ)/2
  have ha : 0 < a := by unfold a;positivity
  obtain ⟨l,r,hl,hr,h⟩ := gamma_uniform ha hb
  have hc : ContinuousOn (fun x : ℝ => x^(a-1)) (Icc β (β+γ)) :=
    continuousOn_id.rpow_const fun x hx => .inl (hb.trans_le hx.1).ne'
  have ne := nonempty_Icc.mpr (show β ≤ β+γ from le_add_of_nonneg_right hg)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ne hc
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn ne hc
  have hp := hb.trans_le hx.1
  have hq := hb.trans_le hy.1
  let k := T^(-β)/Gamma a
  have hk : 0 < k := div_pos (rpow_pos_of_pos hT _) (Gamma_pos_of_pos ha)
  refine ⟨x^(a-1)*l*k,y^(a-1)*r*k,by positivity,by positivity,fun t ht => ?_⟩
  obtain ⟨hz,hw⟩ := threshold_range hb hg (log_one ht)
  have p := h _ hz
  rw [cost_exact hn hT ht hb hg]
  exact ⟨mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul (hmin hw) p.1 hl.le
      (rpow_nonneg (hb.trans_le hw.1).le _)) hk.le) (model_pos ht _ _).le,
    mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul (hmax hw) p.2 (hl.le.trans p.1)
      (rpow_nonneg hq.le _)) hk.le) (model_pos ht _ _).le⟩

theorem moving_measurable {n : ℕ} (hn : 0 < n) {T β γ : ℝ}
    (hb : 0 < β) (hg : 0 ≤ γ) :
    AEStronglyMeasurable (excursion n T β γ) (volume.restrict (Ioc 0 (T/exp 1))) := by
  let a := (n:ℝ)/2
  have e : Measurable fun t : ℝ => t^(-1-a) *
      (upperIncompleteGamma a (threshold β γ (log (T/t)))/Gamma a) := by
    refine Measurable.mul (by fun_prop) (Measurable.div_const ((gamma_measurable a).comp ?_) _)
    unfold threshold
    fun_prop
  refine e.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (s:=Ioc 0 (T/exp 1)) measurableSet_Ioc] with t ht
  rw [excursion,midpoint_tail hn (hb.le.trans (threshold_range hb hg (log_one ht)).1) ht.1]
