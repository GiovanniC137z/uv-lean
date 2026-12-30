import UV.TorBubbleCost

/-! A finite absolute chain at order 2n forces one inverse 2n
moment. No independence of depth samples is used. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
namespace UV.SoftMass.Torus
open EuclideanLattice

theorem lower_near_zero {m e : ℝ} (hm : 0<m) (he : e≠0) (Q : DiracMomentum)
    (i : Fin 4) : ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ ∀ L ∈ Ioc (0:ℝ) δ,
      c/L^2 ≤ |bubble L m e i Q| := by
  let c := e^2/(64*π^2)/2
  have hp : 0 < e^2/(64*π^2) := by positivity
  have h := (bubble_limit hm e i Q).abs
  have ha : c < |-(e^2)/(64*π^2)| := by rw [neg_div,abs_neg,abs_of_pos hp];unfold c;linarith
  obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h.eventually_const_lt ha)
  refine ⟨c,δ,half_pos hp,hδ,fun L hL => (div_le_iff₀ (pow_pos hL.1 2)).mpr ?_⟩
  have hc : c < |L^2*bubble L m e i Q| := hb hL
  rw [abs_mul,abs_of_nonneg (sq_nonneg L),mul_comm] at hc
  exact hc.le

theorem finite_average {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ L ∂μ, 0≤L)
    {m e : ℝ} {Q : DiracMomentum} (hq : Q≠0) {i : Polar Q} {n : ℕ}
    (hf : graphCost μ m e Q i n < ⊤) :
    (∫⁻ L,routeCost m e Q i n L ∂μ) < ⊤ := by
  rw [graph_cost_eq hμ] at hf
  have hq' := norm_pos_iff.mpr hq
  have hw : 0 < ENNReal.ofReal (exchangeWeight Q n) := by unfold exchangeWeight;positivity
  rcases ENNReal.mul_lt_top_iff.mp hf with h|h|h
  · exact h.2
  · exact (hw.ne' h).elim
  rw [h];exact ENNReal.zero_lt_top

theorem forced_moment {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ L ∂μ, 0≤L)
    {m e : ℝ} (hm : 0<m) (he : e≠0) {Q : DiracMomentum} (hq : Q≠0)
    {i : Polar Q} {n : ℕ} (hf : graphCost μ m e Q i n < ⊤) :
    (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(2*n))⁻¹ ∂μ) < ⊤ := by
  obtain ⟨c,δ,hc,hδ,h⟩ := lower_near_zero hm he Q i
  let C := ENNReal.ofReal (c^n)⁻¹
  let D := ENNReal.ofReal (δ^(2*n))⁻¹
  have hg := finite_average hμ hq hf
  have h0 : (∫⁻ L, D+C*routeCost m e Q i n L ∂μ) < ⊤ := by
    rw [lintegral_add_left measurable_const,lintegral_const,
      lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top _ _),ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg⟩
  refine lt_of_le_of_lt ((lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)) h0
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with L hL
  rcases le_total L δ with hd|hd
  · refine (le_add_left ?_ : _ ≤ D+C*routeCost m e Q i n L)
    refine le_trans ?_ (mul_le_mul_left' (route_bound hm hL.1 e Q i n) C)
    unfold C
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have b := pow_le_pow_left₀ (div_nonneg hc.le (sq_nonneg L)) (h L ⟨hL.1,hd⟩) n
    rw [div_pow,←pow_mul,div_le_iff₀ (pow_pos hL.1 _)] at b
    have hl := hL.1
    rw [inv_mul_eq_div,←one_div (L^(2*n)),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact b
  refine le_add_right ?_
  unfold D
  apply ENNReal.ofReal_le_ofReal
  gcongr
