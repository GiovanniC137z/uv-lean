import UV.PhotonLimitStable
import UV.PhotonLimitFubini

/-! The expected weighted path norm is bounded by the uniform L² cost of the samples times the deterministic tail integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Law
variable (D:Law)


namespace Version
open Tempered
variable {D} {E:Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X:E→D.H} (r:D.Version X) (μ:Measure E)

def size (ω:D.Ω):=∫ x,‖tail μ x*r.value x ω‖ ∂μ
omit [BorelSpace E] in
theorem positive (ω:D.Ω):0≤r.size μ ω:=integral_nonneg fun _=>norm_nonneg _

variable [SFinite μ] [μ.HasTemperateGrowth]
omit [BorelSpace E] in
theorem expected {M:ℝ} (b:∀ x,‖X x‖≤M)
    (i:Integrable (r.series (tail μ)) (μ.prod D.μ)):
    Integrable (r.size μ) D.μ ∧ (∫ ω,r.size μ ω ∂D.μ)≤(∫ x,‖tail μ x‖ ∂μ)*M:=by
  refine ⟨i.norm.integral_prod_right,?_⟩
  change (∫ ω,∫ x,‖r.series (tail μ) (x,ω)‖ ∂μ ∂D.μ)≤_
  rw [←integral_prod_symm _ i.norm,integral_prod _ i.norm,←integral_mul_const]
  refine integral_mono i.norm.integral_prod_left ((tail_int μ).norm.mul_const M) ?_
  intro x
  simp only [series,norm_mul,integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ((D.mean_abs (X x)).trans (b x))
  filter_upwards [r.agrees x] with ω h
  exact congrArg norm h
end Version

end Law
end UV.PhotonLimit
