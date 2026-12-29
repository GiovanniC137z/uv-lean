import UV.OpticalEndpointBundleParseval
import UV.OpticalEndpointBundleHolder

/-! Hilbert–Schmidt prices measured in discrete columns or by a continuous Parseval frame. The proof takes absolute squares before any exchange. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Z:Type} [MeasurableSpace Z] {ν:Measure Z}

variable {I:Type} [Countable I] (b:HilbertBasis I ℂ H)

def HS (T:H→L[ℂ]H) (C:ℝ≥0∞) := (∑' i,‖T (b i)‖ₑ^2)≤C^2

omit [Countable I] in
theorem columns_enorm (x:H) : (∑' i,‖⟪b i,x⟫‖ₑ^2)=‖x‖ₑ^2 := by
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] using column_energy b x

omit [Countable I] in
theorem HS.mono {T:H→L[ℂ]H} {C D:ℝ≥0∞} (h:HS b T C) (d:C≤D) : HS b T D :=
  le_trans h (ENNReal.pow_le_pow_left d)

omit [Countable I] in
theorem HS.left {T:H→L[ℂ]H} {C:ℝ≥0∞} (h:HS b T C) (R:H→L[ℂ]H) :
    HS b (R*T) (‖R‖ₑ*C) := by
  rw [HS,mul_pow]
  refine le_trans ?_ (mul_le_mul' le_rfl h)
  rw [←ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i=>?_
  rw [ContinuousLinearMap.mul_apply,←mul_pow]
  apply ENNReal.pow_le_pow_left
  simp only [←ofReal_norm_eq_enorm,←ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (R.le_opNorm _)

variable [CompleteSpace H]
omit [Countable I] in
theorem HS.flip {T:H→L[ℂ]H} {C:ℝ≥0∞} (h:HS b T C) : HS b T.adjoint C := by
  unfold HS at *
  simp_rw [←columns_enorm b (T.adjoint _),ContinuousLinearMap.adjoint_inner_right,
    swap_enorm]
  rw [ENNReal.tsum_comm]
  simp_rw [columns_enorm]
  exact h

namespace Waves
variable (w:Waves Z H) (μ:Measure Z) (t:w.tight μ)
omit [CompleteSpace H] in
theorem power_sq (x:H) : (∫⁻ z,‖w.coeff x z‖ₑ^2 ∂μ)=w.power μ x := by
  simp only [power,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

include t in
theorem operator_square {T:H→L[ℂ]H} {C:ℝ≥0∞} (h:HS b T C) :
    (∫⁻ z,‖T (w.ψ z)‖ₑ^2 ∂μ)≤C^2 := by
  have a (i:I) : Measurable (fun z=>‖⟪b i,T (w.ψ z)⟫‖ₑ^2) :=
    ((stronglyMeasurable_const.inner (T.continuous.comp_stronglyMeasurable w.m)).measurable.enorm).pow_const _
  simp_rw [←columns_enorm b (T _)]
  rw [lintegral_tsum (fun i=>(a i).aemeasurable)]
  have e (i:I) : (∫⁻ z,‖⟪b i,T (w.ψ z)⟫‖ₑ^2 ∂μ)=‖T.adjoint (b i)‖ₑ^2:=by
    simp_rw [←ContinuousLinearMap.adjoint_inner_left]
    rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),←t,←power_sq]
    exact lintegral_congr fun z=>by rw [coeff,swap_enorm]
  simp_rw [e]
  exact h.flip b

end Waves

end Magnetic

end UV.OpticalMoment
