import UV.MarginalMarkedLaw

/-! Finiteness at every positive depth and the sharp integrated
criterion for a law carried by (0,1]. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal
namespace UV.Marginal

theorem value_eq {last : ℝ} (hl : last ≠ 0) {cs : List ℝ} (hs : ∀ c ∈ cs, c ≠ 0)
    (m τ : ℝ) :
    value last cs m τ =
      ∫⁻ s, ENNReal.ofReal (density last cs s) * ENNReal.ofReal (mark m τ s) :=
  push_score hl hs (mark_meas m τ)

theorem value_measurable {last : ℝ} (hl : last ≠ 0) {cs : List ℝ} (hs : ∀ c ∈ cs, c ≠ 0)
    (m : ℝ) : Measurable (value last cs m) := by
  rw [funext (value_eq hl hs m)]
  have e := (density_fits hl hs).1
  exact Measurable.lintegral_prod_right' (f:=fun p : ℝ × ℝ =>
    ENNReal.ofReal (density last cs p.2)*ENNReal.ofReal (mark m p.1 p.2)) (by unfold mark;fun_prop)

theorem fixed_depth {last : ℝ} (hl : last ≠ 0) {cs : List ℝ} (hs : ∀ c ∈ cs, c ≠ 0)
    {m τ : ℝ} (hm : 0 ≤ m) (ht : 0 < τ) : value last cs m τ < ⊤ := by
  obtain ⟨_,b,_,_,e⟩ := many_marks hl hs hm
  have h := (e (min τ 1) ⟨lt_min ht zero_lt_one,min_le_right _ _⟩).2
  refine lt_of_le_of_lt ?_ (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  rw [value_eq hl hs,value_eq hl hs]
  refine lintegral_mono fun x => mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le
  unfold mark
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _))) (by positivity)

theorem depth_criterion {last : ℝ} (hl : last ≠ 0) {cs : List ℝ} (hs : ∀ c ∈ cs, c ≠ 0)
    {m : ℝ} (hm : 0 ≤ m) (μ : Measure ℝ) (hp : ∀ᵐ τ ∂μ, τ ∈ Ioc (0:ℝ) 1) :
    (∫⁻ τ, value last cs m τ ∂μ) < ⊤ ↔
    (∫⁻ τ, ENNReal.ofReal (budget cs.length m τ) ∂μ) < ⊤ := by
  obtain ⟨a,b,ha,_,e⟩ := many_marks hl hs hm
  constructor
  · intro h
    have le := (lintegral_mono_ae (hp.mono fun τ ht => (e τ ht).1)).trans_lt h
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at le
    by_contra hf
    rw [top_unique (not_lt.mp hf),ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at le
    exact lt_irrefl _ le
  intro h
  refine (lintegral_mono_ae (hp.mono fun τ ht => (e τ ht).2)).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

end UV.Marginal
