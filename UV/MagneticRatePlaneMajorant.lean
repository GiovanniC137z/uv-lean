import UV.MagneticRatePlaneOperator

/-! One absolutely summable power-series tail controls all proper times on the region |b| t ≤ r. Its coefficients are independent of the duration and the field. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

variable (m : Medium) {t r : ℝ}

theorem word_norm (ht : 0 < t) (k : ℕ) :
    ‖word m.M (fun n => ordered m.W n t) k‖ ≤ (m.M + m.D)^k := by
  have hM := (m.pos.trans m.decay).le
  rw [word,←shift_mass hM m.pos.le]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by simpa using m.op_est ht n) (abs_nonneg _)

def major (r : ℝ) (k : ℕ) : ℝ :=
  |analyticLoss.coeff (k+2)| * r^k * (m.M+m.D)^(k+2)

theorem major_summable (hr : 0 < r) (h : r * (m.M+m.D) < analyticLoss.radius) :
    Summable (major m r) := by
  have hp := add_pos (m.pos.trans m.decay) m.pos
  have hf := (analyticLoss.at_clock (b := 1) hr hp
    (by rwa [one_mul,abs_of_pos (mul_pos hr hp)])).summable.norm
  have hs := (summable_nat_add_iff 2).mpr hf
  refine (hs.mul_right (r^2)⁻¹).congr ?_
  intro k
  simp only [Expansion.weights,one_pow,one_mul,norm_mul,norm_pow,Real.norm_eq_abs,
    abs_of_pos hr,abs_of_pos hp,major]
  rw [pow_add r]
  field_simp

end UV.HorizontalField.Cartesian
