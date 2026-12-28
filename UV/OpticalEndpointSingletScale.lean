import UV.OpticalEndpointSingletPacket

/-! Restore an arbitrary finite normalization for a moving field. The unscaled amplitude is recovered pointwise, prior to a contraction or common time integration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace MovingPacket

def rescale (F : ℝ→ℝ→Photon→ℂ)
    (m : Measurable (fun u : ℝ × ℝ × Photon=>F u.1 u.2.1 u.2.2))
    (c : ∀ z,Continuous (fun u : ℝ × ℝ=>F u.1 u.2 z))
    {D : ℝ} (h : 0<D)
    (b : ∀ r∈Ioc (0:ℝ) 1,∀ t,(∫⁻ z,‖F r t z‖ₑ^2 ∂photonLaw)≤ENNReal.ofReal (D^2)) :
    MovingPacket where
  value r t z:=(D:ℂ)⁻¹*F r t z
  m:=measurable_const.mul m
  c z:=continuous_const.mul (c z)
  small r hr t:=by
    have d : 0≤D⁻¹:=(inv_pos.mpr h).le
    have k : ‖(D:ℂ)⁻¹‖ₑ^2=ENNReal.ofReal (D⁻¹^2) := by
      rw [←ofReal_norm_eq_enorm,norm_inv,Complex.norm_real,Real.norm_of_nonneg h.le,
        ENNReal.ofReal_pow d]
    simp only [enorm_mul,mul_pow,k]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (b r hr t)).trans_eq ?_
    rw [←ENNReal.ofReal_mul (sq_nonneg _),←mul_pow,inv_mul_cancel₀ h.ne',one_pow,
      ENNReal.ofReal_one]

theorem restore (F : ℝ→ℝ→Photon→ℂ)
    (m : Measurable (fun u : ℝ × ℝ × Photon=>F u.1 u.2.1 u.2.2))
    (c : ∀ z,Continuous (fun u : ℝ × ℝ=>F u.1 u.2 z))
    {D : ℝ} (h : 0<D)
    (b : ∀ r∈Ioc (0:ℝ) 1,∀ t,(∫⁻ z,‖F r t z‖ₑ^2 ∂photonLaw)≤ENNReal.ofReal (D^2))
    (r t : ℝ) (z : Photon) :
    (D:ℂ)*(rescale F m c h b).value r t z=F r t z :=
  mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr h.ne') _

end MovingPacket

end UV.OpticalMoment
