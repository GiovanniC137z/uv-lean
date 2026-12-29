import UV.PhotonLimitCompareSeries

/-! Restoring the exponential of the closed-word logarithm in a bounded Weyl observable. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
namespace Comparison
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
namespace Params
variable (D:Params) (μ:Measure X) [IsProbabilityMeasure μ] (U:Sheet X)

def term (r:ℕ) (x:X):ℂ:=D.monomial U r x/r.factorial
def weight (x:X):ℂ:=(exp (D.value U x):ℂ)*character (U.p x)
def rate (r:ℕ):=D.size^r/r.factorial

theorem rate_sum:Summable D.rate:=(NormedSpace.expSeries_div_hasSum_exp ℝ D.size).summable

theorem term_m (r:ℕ):Measurable (D.term U r):=(D.mono_m U r).div_const _

theorem term_b (r:ℕ) (x:X):‖D.term U r x‖≤D.rate r:=by
  rw [term,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (D.mono_b U r x) (Nat.cast_nonneg _)

theorem series (x:X):D.weight U x=∑' r,D.term U r x:=by
  rw [weight,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ,
    ←(NormedSpace.expSeries_div_hasSum_exp ℂ (D.value U x:ℂ)).tsum_eq,←tsum_mul_right]
  exact tsum_congr fun r=>by rw [term,monomial,div_mul_eq_mul_div]

theorem weighted:(∫ x,D.weight U x ∂μ)=∑' r,D.moment μ U r /r.factorial:=by
  simp_rw [D.series U]
  rw [sum_expect μ (D.term U) D.rate_sum (D.term_m U) (D.term_b U)]
  exact tsum_congr fun r=>integral_div _ _

end Params
end Comparison
end UV.PhotonLimit
