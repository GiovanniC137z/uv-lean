import UV.ZeroKuboCurvature

/-! The finite-dimensional susceptibility comparison. It applies to
an arbitrary continuous bounded interaction with the stated central
second difference, even when the projected mean is nonzero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {V : Cube n → ℝ} (hv : BoundedLog V) (u : Cube n)
    {δ : ℝ} (hd : Curvature V δ)

def connected (V : Cube n → ℝ) (u : Cube n) :=
  moment V u 2 0/Z V u 0-(moment V u 1 0/Z V u 0)^2

theorem compare_zero (V : Cube n → ℝ) (a : ℝ) :
    comparison V u 0 a=twoTilts V u 0 := by simp [comparison,twoTilts,freePrice,sq]

theorem steps_zero (V : Cube n → ℝ) (a : ℝ) :
    gaussianStep V u a 0=oppositeStep V u 0 := by
  simp [gaussianStep,oppositeStep]
  ring

include hv
theorem centered_product :
    2*connected V u*(Z V u 0)^2 =
      2*(moment V u 2 0*Z V u 0-(moment V u 1 0)^2) := by
  have h := (Z_pos hv u 0).ne'
  unfold connected
  field_simp

include hd
theorem comparison_lower (hδ : 0≤δ) : quad u/(1+δ) ≤ connected V u := by
  have hi := compare_slope (comparison_step u V (1+δ)) (opposite_step hv u)
    (second_price u V _) (second_tilt hv u) (compare_zero u V _) (steps_zero u V _)
    (tilt_lower hv hd u · hδ)
  rw [←centered_product hv, mul_div_assoc] at hi
  exact le_of_mul_le_mul_left
    (le_of_mul_le_mul_right hi (sq_pos_of_pos (Z_pos hv u 0))) (by norm_num : (0:ℝ)<2)

theorem comparison_upper (hδ : δ<1) : connected V u ≤ quad u/(1-δ) := by
  have hi := compare_slope (opposite_step hv u) (comparison_step u V (1-δ))
    (second_tilt hv u) (second_price u V _) (compare_zero u V _).symm (steps_zero u V _).symm
    (tilt_upper hv hd u · hδ)
  rw [←centered_product hv, mul_div_assoc] at hi
  exact le_of_mul_le_mul_left
    (le_of_mul_le_mul_right hi (sq_pos_of_pos (Z_pos hv u 0))) (by norm_num : (0:ℝ)<2)

end UV.SlabPhoton
