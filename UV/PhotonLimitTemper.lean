import Mathlib.Analysis.Distribution.SchwartzSpace

/-! Integrability against one polynomially decaying weight produces a continuous functional on all real Schwartz tests. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Tempered
variable {E:Type} [NormedAddCommGroup E] [MeasurableSpace E] {μ:Measure E}


def tail (μ:Measure E) (x:E):=(1+‖x‖)^(-(μ.integrablePower:ℝ))
theorem tail_ct (μ:Measure E):Continuous (tail μ):=by
  unfold tail
  simp_rw [show ∀ x:E,(1+‖x‖)^(-(μ.integrablePower:ℝ))=((1+‖x‖)^(μ.integrablePower:ℝ))⁻¹ from fun x=>Real.rpow_neg (by positivity) _,Real.rpow_natCast]
  exact ((continuous_const.add continuous_id.norm).pow _).inv₀ (fun _=>by positivity)
theorem tail_int (μ:Measure E) [μ.HasTemperateGrowth]:Integrable (tail μ) μ:=
  SchwartzMap.integrable_pow_neg_integrablePower μ

open SchwartzMap
variable [NormedSpace ℝ E]
def control (μ:Measure E) (f:SchwartzMap E ℝ):=2^μ.integrablePower*
  ((Finset.Iic (μ.integrablePower,0)).sup (schwartzSeminormFamily ℝ E ℝ) f)
theorem dominates (μ:Measure E) (f:SchwartzMap E ℝ) (x:E):
    ‖f x‖≤tail μ x*control μ f:=by
  rw [tail,control,rpow_neg (by positivity),←div_eq_inv_mul,le_div_iff₀' (by positivity),rpow_natCast]
  simpa only [norm_iteratedFDeriv_zero] using one_add_le_sup_seminorm_apply
    (m:=(μ.integrablePower,0)) (k:=μ.integrablePower) (n:=0) le_rfl le_rfl f x

variable {g:E→ℝ} (a:Measurable g) (i:Integrable (fun x=>tail μ x*g x) μ)
theorem weighted_bound (f:SchwartzMap E ℝ) (g:E→ℝ) (x:E):
    ‖f x*g x‖≤‖tail μ x*g x‖*control μ f:=by
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (show 0≤tail μ x from by unfold tail;positivity)]
  exact (mul_le_mul_of_nonneg_right (dominates _ _ _) (norm_nonneg _)).trans_eq (mul_right_comm ..)

variable [BorelSpace E]
include a i
theorem smear_int (f:SchwartzMap E ℝ):Integrable (fun x=>f x*g x) μ:=
  (i.norm.mul_const (control μ f)).mono' (f.continuous.measurable.mul a).aestronglyMeasurable
    (ae_of_all _ (weighted_bound f g))

def asDistribution:SchwartzMap E ℝ→L[ℝ] ℝ:=by
  refine mkCLMtoNormedSpace (fun f=>∫ x,f x*g x ∂μ) ?_ ?_ ?_
  · intro f h
    simp only [SchwartzMap.add_apply,add_mul]
    exact integral_add (smear_int a i f) (smear_int a i h)
  · intro c f
    simp only [SchwartzMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,RingHom.id_apply]
  refine ⟨Finset.Iic (μ.integrablePower,0),(∫ x,‖tail μ x*g x‖ ∂μ)*2^μ.integrablePower,
    by positivity,fun f=>?_⟩
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (smear_int a i f).norm (i.norm.mul_const _) (weighted_bound f g)).trans
  rw [integral_mul_const,control,mul_assoc]

end Tempered
end UV.PhotonLimit
