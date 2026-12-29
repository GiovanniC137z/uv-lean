import UV.RelativisticFlightTowerTransversePay

/-! The fractional gain is obtained from the integrated second moment of the compensated current. No product of marks is replaced by a product of independent averages. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

theorem scaled {m a:ℝ} (hm:0<m) (s u:ℝ) (z:Photon) (k:z.1≠0) {e:S}
    (h:‖e‖≤1) (o:⟪M.momentum z.1,e⟫=0) (hn:0<n) (g:(2*n:ℕ)*a≤1):
    (∫⁻ f,‖raised M a s u z e f‖ₑ^(2*n) ∂Flight.law m M.T)≤
      ENNReal.ofReal (flightFee M n):=by
  have h1:=price M hm s u z k h o hn
  let p:=M.momentum z.1
  have l:=Real.rpow_pos_of_pos (L_pos p) a
  unfold raised
  simp only [enorm_mul,mul_pow]
  simp only [enorm_mul,mul_pow] at h1
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
  apply (mul_le_mul' le_rfl h1).trans
  rw [←ofReal_norm_eq_enorm,Complex.norm_real,Real.norm_of_nonneg l.le,
    ←ENNReal.ofReal_pow l.le,←ENNReal.ofReal_mul (pow_nonneg l.le _)]
  exact ENNReal.ofReal_le_ofReal (enhanced M g p)

theorem spatial_moment {m a:ℝ} (hm:0<m) (s u:ℝ) (z:Photon) {e:S}
    (h:‖e‖≤1) (o:⟪M.momentum z.1,e⟫=0) (hn:0<n) (g:(2*n:ℕ)*a≤1):
    (∫⁻ f,‖spatial M s u z e f‖ₑ^(2*n) ∂Flight.law m M.T)≤
      ENNReal.ofReal (flightFee M n*cover M a z^(2*n)):=by
  by_cases k:z.1=0
  · simp [spatial,lineT,k,hn.ne']
  have p:=mul_nonneg (tail_pos a (M.momentum z.1)).le (sqrt_nonneg (M.lineT z))
  simp_rw [split M a s u z e,enorm_mul,mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top),←ofReal_norm_eq_enorm,
    Complex.norm_real,Real.norm_of_nonneg p,←ENNReal.ofReal_pow p,mul_comm (flightFee M n),
    ENNReal.ofReal_mul (pow_nonneg (roof_nn ..) _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ p (sky_le ..) _))
    (scaled M hm s u z k h o hn g)

end Visits
end Tower
end Model
end UV.OpticalMoment
