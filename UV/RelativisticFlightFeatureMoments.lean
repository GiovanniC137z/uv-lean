import UV.RelativisticFlightFeature

/-! The complete 2n-th Maxwell-feature estimate under the exact Lévy density. The constant is independent of the optical height. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

variable {m a:ℝ}
def displacementPrice (m:ℝ) (n:ℕ):=∫ z,‖shift z‖^(2*n) ∂leaps m
theorem feature_moments {δ:Fin 3→ℝ} {d V:ℝ} (hd:0<d) (hδ:∀ i,d≤δ i) (hv:0<V)
    (hm:0<m) {n:ℕ} (hn:0<n):
    ∃ C:ℝ,0<C ∧ ∀ a:ℝ,0<a→(∫⁻ z,ENNReal.ofReal (feature δ V a z^(2*n)) ∂levy m)≤
      ENNReal.ofReal (C*(1+a⁻¹)):=by
  obtain ⟨K,k,e⟩:=UV.ClosedReturn.flight_variance hd hδ hv
  let G:=K^(2*n)*2^(2*n)
  have l:0<G:=by unfold G;positivity
  have b:0≤displacementPrice m n:=integral_nonneg fun _=>by positivity
  have r:=second_nn
  refine ⟨G*(displacementPrice m n+(1+second)),by positivity,?_⟩
  intro a ha
  let f:=fun z:Leap=>‖shift z‖^(2*n)+fractionPay a z
  have u:Integrable f (leaps m):=(jump_powers hm hn).add (fraction_i ..)
  have c (z):0≤G*f z:=by
    have x:=frac_cost ha hn z
    have y:=frac_nn ha (shift z)
    exact mul_nonneg l.le (add_nonneg (by positivity) ((pow_nonneg y _).trans x))
  rw [jump_integral m (((feature_m δ V a).pow_const _).ennreal_ofReal)]
  refine le_trans (b:=∫⁻ z,ENNReal.ofReal (G*f z) ∂leaps m) (lintegral_mono fun z=>?_) ?_
  · apply ENNReal.ofReal_le_ofReal
    refine (pow_le_pow_left₀ (sqrt_nonneg _) (e a ha (shift z)) (2*n)).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (sum_pos_power _ _ (norm_nonneg _) (frac_nn ha _) _)
      (pow_nonneg k.le _)).trans (by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (frac_cost ha hn z)) l.le)
  rw [←ofReal_integral_eq_lintegral_ofReal (u.const_mul G) (.of_forall c),integral_const_mul,
    show f=(fun z:Leap=>‖shift z‖^(2*n)+fractionPay a z) from rfl,
    integral_add (jump_powers hm hn) (fraction_i ..)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc G]
  apply mul_le_mul_of_nonneg_left _ l.le
  exact (add_le_add le_rfl (fraction_mass hm ha)).trans (by
    change displacementPrice m n+_≤_
    nlinarith [mul_nonneg b (inv_nonneg.mpr ha.le)])


end UV.Flight
