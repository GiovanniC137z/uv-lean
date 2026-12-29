import UV.PhotonLimitCompareSheet

/-! Uniformly summable bounds permit the two changes in order between integration and the determinant series. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
namespace Comparison
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem sum_expect (μ:Measure X) [IsProbabilityMeasure μ] (f:ℕ→X→ℂ)
    {b:ℕ→ℝ} (a:Summable b) (m:∀ n,Measurable (f n)) (e:∀ n x,‖f n x‖≤b n):
    (∫ x,∑' n,f n x ∂μ)=∑' n,∫ x,f n x ∂μ:=by
  symm
  apply integral_tsum_of_summable_integral_norm
  · exact fun n=>(integrable_const _).mono' (m n).aestronglyMeasurable (ae_of_all _ (e n))
  exact a.of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _)
    (fun n=>(integral_mono ((integrable_const _).mono' (m n).aestronglyMeasurable (ae_of_all μ (e n))).norm (integrable_const _) (e n)).trans_eq (by simp))

theorem limit_expect (μ:Measure X) [IsProbabilityMeasure μ]
    (f:ℕ→ℕ→X→ℂ) (g:ℕ→ℂ) {b:ℕ→ℝ} (a:Summable b)
    (m:∀ n r,Measurable (f n r)) (e:∀ n r x,‖f n r x‖≤b r)
    (h:∀ r,Tendsto (fun n=>∫ x,f n r x ∂μ) atTop (𝓝 (g r))):
    Tendsto (fun n=>∫ x,∑' r,f n r x ∂μ) atTop (𝓝 (∑' r,g r)):=by
  have t:=tendsto_tsum_of_dominated_convergence
    (f:=fun n r=>∫ x,f n r x ∂μ) a h
    (Eventually.of_forall fun n r=>norm_integral_le_of_norm_le_const
      (ae_of_all _ (e n r)) |>.trans (by simp))
  exact t.congr (fun n=>(sum_expect μ (f n) a (m n) (e n)).symm)

namespace Params
variable (D:Params) (μ:Measure X) [IsProbabilityMeasure μ] (U:Sheet X)

def monomial (r:ℕ) (x:X):ℂ:=(D.value U x:ℂ)^r * character (U.p x)
def moment (r:ℕ):=∫ x,D.monomial U r x ∂μ

theorem mono_m (r:ℕ):Measurable (D.monomial U r):=
  ((Complex.measurable_ofReal.comp (D.value_m U)).pow_const _).mul
    (character_cont.measurable.comp U.mp)

theorem mono_b (r:ℕ) (x:X):‖D.monomial U r x‖≤D.size^r:=by
  rw [monomial,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,character,
    Complex.norm_exp_ofReal_mul_I,mul_one]
  exact pow_le_pow_left₀ (abs_nonneg _) (D.value_le U x) _

theorem mono_int (r:ℕ):Integrable (D.monomial U r) μ:=
  (integrable_const _).mono' (D.mono_m U r).aestronglyMeasurable
    (ae_of_all _ (D.mono_b U r))

end Params
end Comparison
end UV.PhotonLimit
