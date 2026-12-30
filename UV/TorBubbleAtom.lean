import UV.TorBubbleNecessity

/-! Failure at an atom of zero depth and all positive real inverse
moments forced by the chain family. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
namespace UV.SoftMass.Torus

theorem route_at_zero (m e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ)
    {L : ℝ} (hL : 0 < L) : routeCost m e Q i n L ≤ routeCost m e Q i n 0 := by
  unfold routeCost
  apply ENNReal.tsum_le_tsum
  intro ks
  apply ENNReal.ofReal_le_ofReal
  rw [contract_rate L,abs_mul,abs_of_pos (exp_pos _)]
  refine mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le)
    (Finset.sum_nonneg fun _ _ => by unfold rate;positivity)

theorem order_atom {m e : ℝ} (hm : 0<m) (he : e≠0)
    (Q : DiracMomentum) (i : Polar Q) (n : ℕ) (hn : 0<n) :
    routeCost m e Q i n 0 = ⊤ := by
  by_contra h
  let c := (routeCost m e Q i n 0).toReal
  have ht : Tendsto (fun L : ℝ => (L^2)^n*c) (𝓝[>] 0) (𝓝 0) := by
    simpa [hn.ne'] using (((show Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).pow 2).pow n).mul_const c
  have hb := (bubble_limit hm e i Q).abs.pow n
  have bound : |-e^2/(64*π^2)|^n ≤ 0 := by
    refine le_of_tendsto_of_tendsto hb ht ?_
    filter_upwards [self_mem_nhdsWithin] with L hL
    rw [abs_mul,abs_of_nonneg (sq_nonneg L),mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have q := (route_bound hm hL e Q i n).trans (route_at_zero m e Q i n hL)
    exact (ENNReal.ofReal_le_iff_le_toReal h).mp q
  have hp : -e^2/(64*π^2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ he)) (by positivity)
  exact (not_le_of_gt (pow_pos (abs_pos.mpr hp) n)) bound

theorem order_no_atom {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ L ∂μ, 0≤L)
    {m e : ℝ} (hm : 0<m) (he : e≠0) {Q : DiracMomentum} (hq : Q≠0)
    {i : Polar Q} {n : ℕ} (hn : 0<n) (hf : graphCost μ m e Q i n < ⊤) :
    μ {0} = 0 := by
  have ha := ae_lt_top (route_meas m e Q i n) (finite_average hμ hq hf).ne
  refine measure_mono_null ?_ (ae_iff.mp ha)
  rintro L (rfl : L = 0)
  exact not_lt_of_ge (order_atom hm he Q i n hn).ge

theorem necessary_all {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ L ∂μ, 0≤L)
    {m e : ℝ} (hm : 0<m) (he : e≠0) {Q : DiracMomentum} (hq : Q≠0)
    {i : Polar Q} (hf : ∀ n : ℕ, 0 < n → graphCost μ m e Q i n < ⊤) :
    μ {0} = 0 ∧ ∀ s : ℝ,
      (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-s)) ∂μ) < ⊤ := by
  refine ⟨order_no_atom hμ hm he hq (n:=1) (by decide) (hf 1 (by decide)),fun s => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt s
  refine lt_of_le_of_lt (lintegral_mono_ae ?_)
    (forced_moment hμ hm he hq (hf (n+1) (Nat.succ_pos _)))
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with L hL
  apply ENNReal.ofReal_le_ofReal
  rw [←rpow_natCast L (2*(n+1)),←rpow_neg hL.1.le]
  apply rpow_le_rpow_of_exponent_ge hL.1 hL.2
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

end UV.SoftMass.Torus
