import UV.OpticalEndpointExponents

/-! Uniform estimates for a polynomial times the vacuum exponential, integrated against the same two endpoint vectors as the graph. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm

variable {T : ℝ} (P : Cost)

theorem occupy_m (ht : 0<T) : Measurable (occupy P (T:=T)) :=
  UV.OpticalPairVolume.path_occupation_measurable ht.le P.measurable

theorem poly_bound (n : ℕ) (c : ℝ) {x : ℝ} (hx : 0≤x) :
    (1+x)^n * exp (c*x) ≤ exp (((n:ℝ)+|c|)*x) := by
  have h : 1+x≤exp x := (add_comm 1 x).trans_le (Real.add_one_le_exp x)
  rw [add_mul,exp_add,exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h n)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hx)) (by positivity) (by positivity)

def volumePay (n : ℕ) (c : ℝ) (v w : RadialL2) (p : RadialHistory T) :=
  ratio v (p.val 0) * ((1+occupy P p)^n * exp (c*occupy P p)) * ratio w (p.val T)

theorem ratio_m (v : RadialL2) : Measurable (ratio v) := (endpoint v).m
theorem ratio_nn (v : RadialL2) (r : ℝ) : 0 ≤ ratio v r := (endpoint v).nn _

theorem polynomial_moments (ht : 0<T) (n : ℕ) (c : ℝ) :
    ∃ C>0,∀ v w : RadialL2,
      Integrable (volumePay P n c v w) (neutralContinuousRadialLaw ht) ∧
      (∫ p,volumePay P n c v w p ∂neutralContinuousRadialLaw ht) ≤ ‖v‖*(C*‖w‖) := by
  have pp : 0≤(n:ℝ)+|c| := by positivity
  obtain ⟨C,h,b⟩ := positive_moment (scale P pp) ht
  refine ⟨C,h,fun v w=>?_⟩
  have dom (p : RadialHistory T) : volumePay P n c v w p ≤ markedPath (scale P pp) v w p := by
    unfold markedPath volumePay
    rw [show neutralRadialOccupation (scale P pp).V p=_ from occupy_scale P pp p]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (poly_bound n c (occupy_nonneg P ht p)) (ratio_nn ..)) (ratio_nn ..)
  have nn (p : RadialHistory T) : 0 ≤ volumePay P n c v w p := by
    have a := ratio_nn v (p.val 0)
    have d := ratio_nn w (p.val T)
    have u := occupy_nonneg P ht p
    unfold volumePay
    positivity
  have m : Measurable (volumePay P n c v w (T:=T)) :=
    (((ratio_m v).comp (observe 0)).mul (((measurable_const.add (occupy_m P ht)).pow_const n).mul
      (measurable_const.mul (occupy_m P ht)).exp)).mul ((ratio_m w).comp (observe T))
  obtain ⟨a,z⟩ := b v w
  have i := a.mono' m.aestronglyMeasurable (ae_of_all _ fun p =>
    (Real.norm_of_nonneg (nn p)).trans_le (dom p))
  exact ⟨i,(integral_mono i a dom).trans z⟩

end UV.OpticalMoment
