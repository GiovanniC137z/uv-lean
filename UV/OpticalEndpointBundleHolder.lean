import UV.OpticalEndpointBundleMeasure

/-! Two arbitrary nonnegative envelopes, in particular two independent charged legs at a carrier cut. -/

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

theorem two_squares {f g:Z→ℝ≥0∞} {A B:ℝ≥0∞}
    (m:Measurable f) (n:Measurable g) (a:(∫⁻ z,f z^2 ∂ν)≤A^2) (b:(∫⁻ z,g z^2 ∂ν)≤B^2) :
    (∫⁻ z,f z*g z ∂ν)≤A*B := by
  have t:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν
    (show (2:ℝ).HolderConjugate 2 from by rw [Real.holderConjugate_iff];norm_num)
    m.aemeasurable n.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_two,one_div] at t
  have c (x:ℝ≥0∞) : (x^2)^(2:ℝ)⁻¹=x:=by
    simpa only [Nat.cast_ofNat] using ENNReal.pow_rpow_inv_natCast (by norm_num: (2:ℕ)≠0) x
  exact t.trans ((mul_le_mul' (ENNReal.rpow_le_rpow a (by positivity : (0:ℝ)≤2⁻¹))
    (ENNReal.rpow_le_rpow b (by positivity : (0:ℝ)≤2⁻¹))).trans_eq (by rw [c,c]))

theorem swap_enorm (x y:H) : ‖⟪x,y⟫‖ₑ=‖⟪y,x⟫‖ₑ :=by
  rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,norm_inner_symm]


end Magnetic

end UV.OpticalMoment
