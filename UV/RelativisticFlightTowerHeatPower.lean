import UV.RelativisticFlightTowerFee

/-! The displacement in the Wilson derivative pays one power of frequency. Only the fractional gain is paid from the common visit height. -/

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

theorem quadratic {x:ℝ} (h:0≤x):(1+x)^2*exp (-x)≤4:=by
  have a:1+x≤2*exp (x/2):=by linarith [Real.add_one_le_exp (x/2)]
  have g:=pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,sq (exp _),←Real.exp_add,add_halves] at g
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact g.trans_eq (by ring)

theorem extract {a t:ℝ} (h:0<a) (l:a≤1) (g:t∈Ioc (0:ℝ) 1) (p:S):
    t*exp (-t*‖p‖)≤4*t^(-a)*tail a p:=by
  have b:=g.1
  have k:=L_pos p
  have u:0≤t*‖p‖:=mul_nonneg b.le (norm_nonneg _)
  have y:t*L p≤1+t*‖p‖:=by unfold L;rw [mul_add,mul_one]; exact add_le_add g.2 le_rfl
  have c: (t*L p)^(1+a)≤(1+t*‖p‖)^2:=by
    apply (rpow_le_rpow (by positivity) y (by positivity : 0≤1+a)).trans
    exact (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right u)
      (by linarith : 1+a≤(2:ℝ))).trans_eq (rpow_two _)
  have r:= (mul_le_mul_of_nonneg_right c (exp_nonneg (-(t*‖p‖)))).trans (quadratic u)
  rw [Real.mul_rpow b.le k.le,Real.rpow_add b,Real.rpow_one] at r
  rw [tail,Real.rpow_neg b.le,Real.rpow_neg k.le,←div_eq_mul_inv,←div_eq_mul_inv,
    le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),neg_mul]
  convert r using 1
  ring

theorem allowance_many {a t:ℝ} (h:a*n≤1) (g:t∈Ioc (0:ℝ) 1):
    (t^(-a))^n≤t⁻¹:=by
  rw [←Real.rpow_mul_natCast g.1.le,neg_mul,Real.rpow_neg g.1.le]
  exact inv_anti₀ g.1 ((rpow_one t).symm.le.trans (rpow_le_rpow_of_exponent_ge g.1 g.2 h))

end Visits
end Tower
end Model
end UV.OpticalMoment
