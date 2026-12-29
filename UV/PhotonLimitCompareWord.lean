import UV.PhotonLimitCompareFactor

/-! Absolute integrability justifies reversing the word and field integrals in the moment recursion. -/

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

variable (r k:ℕ)

def attach (x:X):ℂ:=-(D.word U k x:ℂ)*D.monomial U r x

theorem attach_meas:Measurable (D.attach U r k):=
  (Complex.measurable_ofReal.comp (D.word_m U k)).neg.mul (D.mono_m U r)

theorem attach_bound (x:X):‖D.attach U r k x‖≤D.bound k *D.size^r:=by
  rw [attach,norm_mul,norm_neg,Complex.norm_real]
  exact mul_le_mul (D.word_le U k x) (D.mono_b U r x) (norm_nonneg _)
    ((norm_nonneg _).trans (D.word_le U k x))

theorem attach_eq:
    (∫ x,D.attach U r k x ∂μ)=
      -(∫ P,∫ x,D.factor U r P x ∂μ ∂words D.L D.R k)/((k:ℂ)+1):=by
  rw [integral_integral_swap (D.factor_int μ U r k),←integral_neg,←integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun x=>?_
  simp only [factor,integral_mul_const,integral_complex_ofReal,attach,word,contribution,
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  ring

theorem recur_at (x:X):D.monomial U (r+1) x=∑' k,D.attach U r k x:=by
  have e:D.value U x= -(∑' k,D.word U k x):=rfl
  simp only [attach,tsum_mul_right,tsum_neg,monomial,e,Complex.ofReal_neg,
    Complex.ofReal_tsum,pow_succ]
  ring

theorem recur:D.moment μ U (r+1)=∑' k,∫ x,D.attach U r k x ∂μ:=by
  rw [moment]
  simp_rw [D.recur_at U r]
  exact sum_expect μ _ (D.price_good.mul_right _) (D.attach_meas U r) (D.attach_bound U r)

end Params
end Comparison
end UV.PhotonLimit
