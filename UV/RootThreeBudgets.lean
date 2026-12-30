import UV.RootLogBudget

/-! All three proper-time budgets with a constant independent of the
positive displacement. The two open ranges cover arbitrary real orders. -/
noncomputable section
open MeasureTheory Set Real
namespace UV.RootVisits

def depthCost (ν D : ℝ) :=
  if 0 < ν then D^(-2*ν) else if ν = 0 then 1+|log D| else 1

theorem power_budget {T D ν : ℝ} (hd : 0 < D) (ht : 0 < T) (hn : 0 < ν) :
    IntegrableOn (rate ν D) (Ioc 0 T) ∧
    (∫ t in Ioc (0:ℝ) T, rate ν D t) ≤ ((2:ℝ)^ν*Gamma ν * (4:ℝ)^ν)*D^(-2*ν) := by
  have h : 0 < D^2/4 := by positivity
  obtain ⟨i,e⟩ := inverse_time_moment hn h ht
  have hx : EqOn (fun t => exp (-(D^2/4/t))/(t^ν*t)) (rate ν D) (Ioc 0 T) := by
    intro t a
    have hp := a.1
    dsimp only
    rw [rate,rpow_sub hp,rpow_neg_one,show -(D^2/4/t) = -D^2/(4*t) by ring]
    ring
  refine ⟨i.congr_fun hx measurableSet_Ioc,?_⟩
  rw [←setIntegral_congr_fun measurableSet_Ioc hx,e]
  have g := Real.Gamma_pos_of_pos hn
  have b := UV.upperIncompleteGamma_exponential_bound hn (div_pos h ht).le
  have d := b.trans (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity))))
  refine (div_le_div_of_nonneg_right d (by positivity : 0 ≤ (D^2/4)^ν)).trans_eq ?_
  rw [div_rpow (sq_nonneg _) (by norm_num),neg_mul,rpow_neg hd.le,
    show (2:ℝ)*ν = (↑(2:ℕ):ℝ)*ν by norm_num,rpow_natCast_mul hd.le,div_div_eq_mul_div]
  ring

theorem constant_budget {T : ℝ} (ht : 0 < T) {ν : ℝ} (hn : ν < 0) (D : ℝ) :
    IntegrableOn (rate ν D) (Ioc 0 T) ∧
    (∫ t in Ioc (0:ℝ) T, rate ν D t) ≤ ∫ t in Ioc (0:ℝ) T, t^(-1-ν) := by
  have i : IntegrableOn (fun t : ℝ => t^(-1-ν)) (Ioc 0 T) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by linarith))
  have g := (ae_restrict_mem (s:=Ioc (0:ℝ) T) (μ:=volume) measurableSet_Ioc).mono
    (fun _ hx => crude hx.1 ν D)
  have hi := i.mono' (measurable_rate ν D).aestronglyMeasurable (by
    filter_upwards [g,ae_restrict_mem measurableSet_Ioc] with t ht hx
    rwa [norm_of_nonneg (rate_nonnegative _ _ hx.1)])
  exact ⟨hi,integral_mono_ae hi i g⟩

theorem three_budgets {T : ℝ} (ht : 0 < T) (ν : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D →
      IntegrableOn (rate ν D) (Ioc 0 T) ∧
      (∫ t in Ioc (0:ℝ) T, rate ν D t) ≤ C * depthCost ν D := by
  rcases lt_trichotomy 0 ν with h|h|h
  · have g := Gamma_pos_of_pos h
    exact ⟨(2:ℝ)^ν*Gamma ν*(4:ℝ)^ν,by positivity,fun D hd => by
      rw [depthCost,if_pos h]
      exact power_budget hd ht h⟩
  · subst ν
    exact ⟨4+|log T|,by positivity,fun D hd => by
      simp only [depthCost,lt_self_iff_false,↓reduceIte]
      exact log_budget hd ht⟩
  refine ⟨1+|∫ t in Ioc (0:ℝ) T, t^(-1-ν)|,by positivity,fun D _ => ?_⟩
  rw [depthCost,if_neg (not_lt_of_ge h.le),if_neg h.ne,mul_one]
  exact ⟨(constant_budget ht h D).1,(constant_budget ht h D).2.trans
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))⟩

end UV.RootVisits
