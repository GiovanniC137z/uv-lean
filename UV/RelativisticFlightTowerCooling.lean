import UV.RelativisticFlightTowerBasis
import UV.RelativisticFlightTowerRotation

/-! Two heat transfers pay for the exact change of internal coordinates, including at arbitrarily small positive visits. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Collar
variable (C:Collar)

theorem absorbed {a:ℝ} (ha:a∈Ioc (0:ℝ) 1) (i:State):
    a*(C.transfer a i.1/C.w i)≤4:=by
  let x:=√a*C.level i.1
  have h:0≤x:=mul_nonneg (sqrt_nonneg _) (C.nn _)
  have v:√a≤1:=sqrt_le_one.mpr ha.2
  have b:√a*C.scale i.1≤2*exp (x/2):=by
    have e:√a*C.scale i.1=√a+x:=by rw [scale,mul_add,mul_one]
    rw [e];linarith [Real.add_one_le_exp (x/2)]
  have t:=pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (C.scale_pos _).le) b 2
  rw [mul_pow,mul_pow,sq_sqrt ha.1.le,sq (exp _),←exp_add,add_halves] at t
  have j:=mul_le_mul_of_nonneg_right t (exp_nonneg (-x))
  rw [mul_assoc _ (exp x),←exp_add,add_neg_cancel,exp_zero,mul_one] at j
  rw [transfer,neg_mul,w,one_div,div_inv_eq_mul,mul_comm (exp _),←mul_assoc]
  exact j.trans_eq (by norm_num)

def coeff (l:ℤ) (a:ℝ) (i j:State):=C.character l a i.1 j.1/(C.w i*C.w j)
theorem coeff_c (l:ℤ) (i j:State):Continuous (fun a=>C.coeff l a i j):=
  (C.character_c l i.1 j.1).div_const _

theorem price (l:ℤ) {a:ℝ} (ha:a∈Ioc (0:ℝ) 1) (i j:State):
    |C.coeff l a i j|≤16/a^2:=by
  have t:=C.w_pos i
  have u:=C.w_pos j
  have p:=ha.1
  have b (q:State):0≤C.transfer a q.1/C.w q:=div_nonneg (exp_nonneg _) (C.w_pos q).le
  rw [le_div_iff₀ (by positivity),coeff,character,abs_div,abs_mul,abs_mul,
    abs_of_pos (show 0<C.transfer a i.1 from exp_pos _),
    abs_of_pos (show 0<C.transfer a j.1 from exp_pos _),abs_of_pos (mul_pos t u)]
  calc
    _=(a*(C.transfer a i.1/C.w i))*(a*(C.transfer a j.1/C.w j))*|C.turn l i.1 j.1|:=by ring
    _≤4*4*1:=mul_le_mul (mul_le_mul (C.absorbed ha _) (C.absorbed ha _)
      (mul_nonneg p.le (b _)) (by norm_num)) (C.turn_cap ..) (abs_nonneg _) (by norm_num)
    _=16:=by norm_num

end Collar
end Tower
end Model
end UV.OpticalMoment
