import UV.MagneticRatePlaneRemainder

/-! The heat operator is bounded uniformly over fields by the free heat mass at the lower comparison rate. This handles |b|t outside the series disk. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

variable (m : Medium) {b t : ℝ}

theorem cardinal_lower (x : ℝ) : 1 ≤ scalarSinhCardinal x := by
  let f (n : ℕ) := x ^ (2 * n) / ((2 * n + 1).factorial : ℝ)
  have hs : Summable f := by
    by_cases hx : x = 0
    · subst x
      apply summable_of_ne_finset_zero (s := {0})
      intro n hn
      have hn' : n ≠ 0 := by simpa using hn
      simp [f,hn']
    convert (Real.hasSum_sinh x).summable.div_const x using 1
    ext n
    simp only [f,pow_succ]
    field_simp [hx]
  have hn (n : ℕ) : 0 ≤ f n := by unfold f;rw [pow_mul];positivity
  change 1 ≤ ∑' n, f n
  exact (by norm_num [f] : 1 = f 0).trans_le (hs.le_tsum 0 fun n _ => hn n)

def mass (m : Medium) := 1 / (4 * π * (m.M-m.D))^2

theorem mass_positive : 0 < mass m := by
  have hp := sub_pos.mpr m.decay
  unfold mass;positivity

theorem band_bound (B : Band b) (ht : 0 < t) :
    ‖bandHeat m B t‖ ≤ mass m / t^2 := by
  have hs := mul_pos ht (sub_pos.mpr m.decay)
  rw [bandHeat,norm_smul,Real.norm_of_nonneg B.positive.le]
  calc
    _ ≤ B.scale * ∫ x,exp (-(t*(m.M-m.D))*x) ∂B.μ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (B.finite _ hs)
        (B.support.mono fun _ hx => fibre_est m ht hx)) B.positive.le
    _ = scalarMagneticDiagonal b (t*(m.M-m.D)) := B.value _ hs
    _ ≤ 1 / (4*π*(t*(m.M-m.D)))^2 := by
      unfold scalarMagneticDiagonal
      exact div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ (cardinal_lower _)) (sq_nonneg _)
    _ = _ := by
      have hp := sub_pos.mpr m.decay
      unfold mass
      field_simp

theorem coarse (ht : 0 < t) (b : ℝ) :
    ‖lossOp m b t - leading b t‖ ≤ 2*mass m/t^2 + b^2 * scalarMagneticQuadratic := by
  have hs : 0 ≤ scalarMagneticQuadratic := by unfold scalarMagneticQuadratic;positivity
  have hh : ‖normalModeHeat t‖ ≤ 1 := by simpa [ordered] using m.op_est ht 0
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le _ _).trans ((add_le_add (band_bound m _ ht) (band_bound m _ ht)).trans_eq
      (by ring))
  rw [leading,norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg (sq_nonneg b)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs hh) (sq_nonneg _)

end UV.HorizontalField.Cartesian
