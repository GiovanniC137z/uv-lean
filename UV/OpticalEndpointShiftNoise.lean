import UV.OpticalEndpointShiftLift

/-! Joint Gaussian characteristic function at real angular momenta. No rounding of the flat-bundle twist. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace CircleClock
open ProbabilityTheory
variable {ι : Type} [Fintype ι]

theorem realChainNorm (V₀ : ι→V) (j : ι→ℝ) (o : ∀ i k,i≠k→inner ℝ (V₀ i) (V₀ k)=0) :
    ‖∑ i,j i • V₀ i‖^2=∑ i,j i^2*‖V₀ i‖^2 := by
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  · intro k _ h
    rw [real_inner_smul_left,real_inner_smul_right,o i k h.symm,mul_zero,mul_zero]
  · exact fun h=>False.elim (h (Finset.mem_univ _))

theorem lift_gaussian (V₀ : ι→V) (j : ι→ℝ) :
    (∫ z,∏ i, Model.carrierPhase (j i) (z (V₀ i)) ∂noise) =
      (Real.exp (-(‖∑ i,j i • V₀ i‖^2/2)):ℂ) := by
  let v:=∑ i,j i • V₀ i
  have h : (∫ z,∏ i, Model.carrierPhase (j i) (z (V₀ i)) ∂noise) =
      charFun (noise.map (fun z=>z v)) 1 := by
    rw [charFun_apply_real,integral_map ((measurable_pi_apply v).aemeasurable :
      AEMeasurable (fun z : Noise=>z v) noise) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [linear_eval V₀ (fun i=>j i)] with z hz
    unfold v
    simp only [Model.carrierPhase,←Complex.exp_sum,←Finset.sum_mul,hz,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_one,one_mul]
  rw [h,scalar,charFun_gaussianReal,Complex.ofReal_exp]
  simp only [NNReal.coe_mk,v]
  congr 1
  push_cast
  ring


end CircleClock

end UV.OpticalMoment
