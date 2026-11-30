import UV.WilsonChargePhase
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Iterated real responses under a probability law with one common
integrable majorant at each order. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivative_measurable {W : ℝ→Ω→E} (meas : ∀ e,AEStronglyMeasurable (W e) μ)
    (smooth : ∀ᵐ y ∂μ,∀ e,DifferentiableAt ℝ (fun v => W v y) e) (e : ℝ) :
    AEStronglyMeasurable (fun y => deriv (fun v => W v y) e) μ := by
  let δ (n : ℕ) : ℝ := 1/(n+1)
  have lim : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall fun n => by change 0<1/((n:ℝ)+1); positivity⟩
  apply aestronglyMeasurable_of_tendsto_ae (u:=atTop) (f:=fun n y => (δ n)⁻¹ • (W (e+δ n) y-W e y))
  · exact fun n => ((meas (e+δ n)).sub (meas e)).const_smul (δ n)⁻¹
  · exact smooth.mono fun _ d => (d e).hasDerivAt.tendsto_slope_zero_right.comp lim

theorem averaged_real_orders (W : ℝ→Ω→E) (base : ∀ e,Integrable (W e) μ)
    (paths : ∀ᵐ y ∂μ,ContDiff ℝ (⊤:ℕ∞) (fun e => W e y))
    (dom : ∀ n : ℕ, ∃ B : Ω→ℝ, Integrable B μ ∧ ∀ᵐ y ∂μ,∀ e,‖iteratedDeriv n (fun v => W v y) e‖≤B y) :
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
    | zero => exact (base e).aestronglyMeasurable
    | succ n ih =>
      have ms := derivative_measurable (W:=J n) ih ((d n).mono (fun y hy t => (hy t).differentiableAt)) e
      exact ms.congr ((d n).mono fun y hy => (hy e).deriv)
  have i (n : ℕ) (e : ℝ) : Integrable (J n e) μ := by
    obtain ⟨B,bi,h⟩ := dom n
    exact bi.mono' (m n e) (h.mono fun y hy => hy e)
  have res (n : ℕ) (e : ℝ) : HasDerivAt (fun v => ∫ y,J n v y ∂μ) (∫ y,J (n+1) e y ∂μ) e := by
    obtain ⟨B,bi,h⟩ := dom (n+1)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0:ℝ)<1)
      (.of_forall (m n)) (i n e) (m (n+1) e) (h.mono fun y hy v _ => hy v) bi
      ((d n).mono fun y hy v _ => hy v)).2
  have id (n : ℕ) : iteratedDeriv n (fun v => ∫ y,W v y ∂μ) = fun v => ∫ y,J n v y ∂μ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext fun v => (res n v).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv (fun n _ => ?_),fun n e => ⟨i n e,congrFun (id n) e⟩⟩
  rw [id]; exact fun e => (res n e).differentiableAt

end UV.WilsonCharge
