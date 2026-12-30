import UV.MarginLimit
import UV.MarginScale

/-! The two exponential bounds with the printed turning radius and an explicit constant uniform over profiles. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.RadialMargin
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.WeightedRadial UV.WeightedRadialSource UV.WeightedRadialCurvatureSource
local notation "μ" => radialMeasure
variable {r q A B δ ε E z : ℝ}


variable {f p : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f p) (S : RadialGroundState f q)
include D

theorem action_ge : 1 ≤ action f p := by
  simpa [D.profile_one,action] using
    (source_finite_action_bounds D (right_mem_Icc.mpr zero_le_one)).1

theorem energy_cost : S.energy ≤ groundCost q * action f p^2 := by
  have ha := action_ge D
  have hpos := action_positive D
  have h1 : (1+action f p)^2≤(2*action f p)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : 1≤action f p^2 := one_le_pow₀ ha
  apply (source_ground_energy_uniform D q S).trans
  unfold groundCost
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg π),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg q)]

theorem exponential (hq : 0<q) (hd : 0<δ) (hd' : δ<1) :
    let A := action f p
    let B := q/A
    let a := radius S.energy δ B
    0<a ∧ a<1 ∧ Integrable (term δ B f S.state) μ ∧
    (∫ r,term δ B f S.state r ∂μ) ≤ 2*exp (δ*B/a^2) ∧
    2*exp (δ*B/a^2) ≤ 2*exp (factor q δ*A^(1/3:ℝ)) := by
  intro A B a
  have hb : 0<B := div_pos hq (action_positive D)
  obtain ⟨ha,heq⟩ := root hb hd hd' S.energy_positive
  have hlt : a<1 := by
    by_contra! hh
    have hc := one_le_pow₀ (one_le_pow₀ hh (n:=2)) (n:=3)
    have he : B^2≤S.energy := lower_energy D S
    have ht : rate δ B < 2*S.energy := by
      unfold rate
      nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg B),S.energy_positive]
    exact (not_le.mpr ht) (heq ▸ le_mul_of_one_le_right
      (by have := S.energy_positive;positivity) hc)
  obtain ⟨hi,hm⟩ := margin D S hq hd hd' (pow_pos ha 2) heq
  refine ⟨ha,hlt,hi,hm,mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) zero_le_two⟩
  exact cost (action_positive D) hq hd hd' (pow_pos ha 2) heq (energy_cost D S)

end UV.RadialMargin
