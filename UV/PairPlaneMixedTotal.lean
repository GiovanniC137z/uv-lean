import UV.PairPlaneMixedLaw

/-! Rooted heat bound with a constant depending only on the number of external labels. Integration runs over the disjoint family of heat simplices. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}
variable {δ : Type} [Fintype δ]
    (T : Momentum →ₗᵢ[ℝ] WilsonBallSpace δ) (L m : ℝ)

def price (n : ℕ) := ∑ j ∈ Finset.range (n+1), vertexPrice j n

theorem price_nn (n : ℕ) : 0 ≤ price n :=
  Finset.sum_nonneg fun _ _ => vertexPrice_nn _ _

def total (a : Axes n) (q : Wave n) (t : ℝ) :=
  ∑ j ∈ Finset.range (n+1), ∫⁻ x, ‖eval T L m a q t x‖ₑ ∂law j n t

theorem total_bound (a : Axes n) (q : Wave n) {t : ℝ} (ht : 0 < t) :
    total T L m a q t ≤
      ENNReal.ofReal (price n * exp (-(m^2)*t) * (t^n/t^2) * demand T L q) := by
  unfold total price
  have h (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
      0 ≤ vertexPrice j n * exp (-(m^2)*t) * (t^n/t^2) * demand T L q :=
    mul_nonneg (mul_nonneg (mul_nonneg (vertexPrice_nn _ _) (exp_pos _).le)
      (by positivity)) (demand_nn _ _ _)
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg h]
  exact Finset.sum_le_sum fun j _ => eval_bound T L m a q ht j

/-- The exponent is a natural subtraction only for at least two external labels. -/
theorem paired_root_bound (hn : 2 ≤ n) (a : Axes n) (q : Wave n) {t : ℝ} (ht : 0 < t) :
    total T L m a q t ≤ ENNReal.ofReal
      (price n * exp (-(m^2)*t) * t^(n-2) * ∏ i, ‖q i‖ * ‖Diagonal.shell T L (q i)‖) := by
  rw [pow_sub₀ _ ht.ne' hn]
  exact total_bound T L m a q ht

theorem proper_time (d : ℕ) (hn : 2 ≤ n) (hL : 0 < L) (hm : 0 < m)
    (a : Axes n) (q : Wave n) :
    (∫⁻ t, ENNReal.ofReal (W d L t/(2*t)) * total T L m a q t ∂dt) < ⊤ := by
  have hp := price_nn n
  have hq := demand_nn T L q
  have h := (cost_int d hn hL hm).const_mul (price n * demand T L q)
  refine lt_of_le_of_lt ?_ (show (∫⁻ t, ‖price n * demand T L q * cost d n L m t‖ₑ ∂dt) < ⊤ from h.2)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hw := (W_le d hL ht').1
  refine (mul_le_mul_of_nonneg_left (total_bound T L m a q ht') (zero_le _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [Real.enorm_of_nonneg (by unfold cost; positivity)]
  congr 1
  unfold cost
  ring

end UV.PairPlane.Rooted
