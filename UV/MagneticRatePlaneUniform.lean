import UV.MagneticRatePlaneGlobal

/-! A single constant works on all fields and all positive proper times. It depends only on the medium. The estimate is in operator norm on the uncontracted normal space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

variable (m : Medium) {b t r : ℝ}

def far (r : ℝ) := 2 * mass m / r^4 + scalarMagneticQuadratic / r^2

theorem far_bound (ht : 0 < t) (hr : 0 < r) (h : r ≤ |b| * t) :
    ‖lossOp m b t - leading b t‖ ≤ b^4*t^2 * far m r := by
  have hm := mass_positive m
  have hs : 0 < scalarMagneticQuadratic := by unfold scalarMagneticQuadratic;positivity
  have h₂ : r^2 ≤ b^2*t^2 := by simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ hr.le h 2
  have h₄ : r^4 ≤ b^4*t^4 := by
    simpa only [←pow_mul, mul_pow,show 2*2=4 from rfl] using pow_le_pow_left₀ (sq_nonneg _) h₂ 2
  apply (coarse m ht b).trans
  rw [far,mul_add]
  refine add_le_add ?_ ?_
  · rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2 * mass m)).trans_eq (by ring)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ b^2*scalarMagneticQuadratic)).trans_eq (by ring)

theorem uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (b t : ℝ), 0 < t →
      ‖lossOp m b t - leading b t‖ ≤ b^4*t^2 * C := by
  have hs : 0 < scalarMagneticQuadratic := by unfold scalarMagneticQuadratic;positivity
  have hm := mass_positive m
  have hp := add_pos m.center m.pos
  have ha := analyticLoss.pos
  let r := (analyticLoss.radius/2) / (m.M+m.D)
  have hr : 0 < r := by unfold r;positivity
  have hh : r * (m.M+m.D) < analyticLoss.radius := by
    unfold r
    rw [div_mul_cancel₀ _ hp.ne']
    exact half_lt_self ha
  refine ⟨max (∑' k,major m r k) (far m r),lt_max_of_lt_right ?_,?_⟩
  · unfold far;positivity
  intro b t ht
  rcases le_total (|b| * t) r with h|h
  · exact (error m ht h hr hh).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  exact (far_bound m ht hr h).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

end UV.HorizontalField.Cartesian
