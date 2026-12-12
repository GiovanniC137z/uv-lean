import UV.WilsonChargeAveragedDerivatives

/-! Real derivatives commute with averaging under bounds local in charge. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem averaged_local_orders (W : ℝ→Ω→E) (base : ∀ e,AEStronglyMeasurable (W e) μ)
    (paths : ∀ᵐ y ∂μ,ContDiff ℝ (⊤:ℕ∞) (fun e => W e y))
    (dom : ∀ n : ℕ, ∀ K : ℝ, ∃ B : Ω→ℝ, Integrable B μ ∧ ∀ᵐ y ∂μ,∀ e : ℝ, ‖e‖ ≤ K → ‖iteratedDeriv n (fun v => W v y) e‖≤B y) :
    ContDiff ℝ (⊤:ℕ∞) (fun e => ∫ y,W e y ∂μ) ∧ ∀ (n : ℕ) (e : ℝ),
      Integrable (fun y => iteratedDeriv n (fun v => W v y) e) μ ∧
      iteratedDeriv n (fun v => ∫ y,W v y ∂μ) e=∫ y,iteratedDeriv n (fun v => W v y) e ∂μ := by
  let J := fun n e y => iteratedDeriv n (fun v => W v y) e
  have d (n : ℕ) : ∀ᵐ y ∂μ, ∀ e, HasDerivAt (fun v => J n v y) (J (n+1) e y) e := by
    filter_upwards [paths] with y hy
    intro e
    simpa only [J,iteratedDeriv_succ] using
      ((hy.differentiable_iteratedDeriv n (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)) e).hasDerivAt
  have m (n : ℕ) (e : ℝ) : AEStronglyMeasurable (J n e) μ := by
    induction n generalizing e with
    | zero => exact base e
    | succ n ih =>
      have ms := derivative_measurable (W:=J n) ih ((d n).mono (fun y hy t => (hy t).differentiableAt)) e
      exact ms.congr ((d n).mono fun y hy => (hy e).deriv)
  have i (n : ℕ) (e : ℝ) : Integrable (J n e) μ := by
    obtain ⟨B,bi,h⟩ := dom n ‖e‖
    exact bi.mono' (m n e) (h.mono fun y hy => hy e le_rfl)
  have res (n : ℕ) (e : ℝ) : HasDerivAt (fun v => ∫ y,J n v y ∂μ) (∫ y,J (n+1) e y ∂μ) e := by
    obtain ⟨B,bi,h⟩ := dom (n+1) (1+‖e‖)
    have near (v : ℝ) (hv : v ∈ ball e 1) : ‖v‖ ≤ 1+‖e‖ :=
      (norm_le_norm_sub_add v e).trans (add_le_add (by simpa only [dist_eq_norm] using le_of_lt (mem_ball.mp hv)) le_rfl)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0:ℝ)<1)
      (.of_forall (m n)) (i n e) (m (n+1) e) (h.mono fun y hy v hv => hy v (near v hv)) bi
      ((d n).mono fun y hy v _ => hy v)).2
  have id (n : ℕ) : iteratedDeriv n (fun v => ∫ y,W v y ∂μ) = fun v => ∫ y,J n v y ∂μ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext fun v => (res n v).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv (fun n _ => ?_),fun n e => ⟨i n e,congrFun (id n) e⟩⟩
  rw [id]; exact fun e => (res n e).differentiableAt

end UV.WilsonCharge
