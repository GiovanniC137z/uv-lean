import UV.MagneticRatePlaneMajorant

/-! After subtracting the n = 0 term the linear term vanishes by parity. Resumming the remaining tail gives a bound uniform in b and t on a common strip. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HorizontalField.Cartesian

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.ExpandedRadialOperator UV.ContinueNormalHolonomy UV.QuarticTrace Real

variable (m : Medium) {t b r : ℝ}

def term (b t : ℝ) (k : ℕ) : NOp :=
  b^(k+2) • ((analyticLoss.coeff k*t^k) • word m.M (fun n => ordered m.W n t) k)

def leading (b t : ℝ) : NOp :=
  b^2 • (scalarMagneticQuadratic • normalModeHeat t)

theorem shifted (ht : 0 < t) (hb : |b| * t ≤ r) (hr : r * (m.M+m.D) < analyticLoss.radius) :
    HasSum (fun k => term m b t (k+2)) (lossOp m b t - leading b t) := by
  have hp := add_pos m.center m.pos
  have h : |b*(t*(m.M+m.D))| < analyticLoss.radius := by
    rw [abs_mul,abs_of_pos (mul_pos ht hp),←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb hp.le).trans_lt hr
  have h₂ : ∑ i ∈ Finset.range 2, term m b t i = leading b t := by
    simp [Finset.sum_range_succ,term,analyticLoss.even 1 (by decide),word,
      shiftTerm,analyticLoss.leading,leading,ordered]
  rw [hasSum_nat_add_iff 2,h₂,sub_add_cancel]
  exact magnetic_series m ht h

theorem term_le (ht : 0 < t) (hb : |b| * t ≤ r) (k : ℕ) :
    ‖term m b t (k+2)‖ ≤ (b^4*t^2) * major m r k := by
  have hb' : 0 ≤ |b| * t := by positivity
  have hp := add_pos m.center m.pos
  simp only [term,norm_smul,norm_pow,norm_mul,Real.norm_eq_abs,abs_of_pos ht]
  calc
    _ ≤ |b|^(k+2+2) * (|analyticLoss.coeff (k+2)| * t^(k+2) * (m.M+m.D)^(k+2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (word_norm m ht _) (by positivity))
        (by positivity)
    _ = b^4*t^2 * (|analyticLoss.coeff (k+2)| * (|b| * t)^k * (m.M+m.D)^(k+2)) := by
      rw [mul_pow,pow_add |b| (k+2),pow_add |b| k, sq_abs,pow_add t]
      ring
    _ ≤ _ := by
      unfold major
      gcongr

theorem error (ht : 0 < t) (hb : |b| * t ≤ r) (hr : 0 < r)
    (h : r * (m.M+m.D) < analyticLoss.radius) :
    ‖lossOp m b t - leading b t‖ ≤ b^4*t^2 * ∑' k, major m r k :=
  (shifted m ht hb h).norm_le_of_bounded ((major_summable m hr h).hasSum.mul_left _)
    (term_le m ht hb)

end UV.HorizontalField.Cartesian
