import UV.RelativisticFlightTowerKernel
import UV.RelativisticFlightTowerSum

/-! A common inverse-quartic envelope for every finite derivative of the scaled spin heat symbol. Each inserted unit polarization retains a full factor of the visit height. -/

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
open UV.FixedShell
open UV.Flight
variable {b:ℕ}

def base (g a:ℝ) (x:S):S:=a⁻¹ • vhop g 1 (a • x)

theorem base_form (g:ℝ) {a:ℝ} (p:0<a) (x:S):base g a x=(g*exp (-(a*‖x‖)^2)) • x:=by
  simp only [base,vhop,twoBandSpatialHop,sqrt_one,one_pow,one_mul,norm_smul,
    Real.norm_of_nonneg p.le,smul_smul]
  rw [mul_comm (g*exp _) a,inv_mul_cancel_left₀ p.ne']

theorem base_scale (g a:ℝ) (u:Directions b) (x:S):
    FixedShell.mark (base g a) u x=(a⁻¹*a^b) • FixedShell.mark (vhop g 1) u (a • x):=by
  let A:=a • ContinuousLinearMap.id ℝ S
  have f:ContDiff ℝ b (vhop g 1):=(vhop_smooth ..).of_le (by exact_mod_cast le_top)
  have d:ContDiff ℝ b (vhop g 1 ∘ A):=f.comp A.contDiff
  unfold FixedShell.mark
  change iteratedFDeriv ℝ b (a⁻¹ • (vhop g 1 ∘ A)) x _=_
  rw [iteratedFDeriv_const_smul_apply d.contDiffAt,ContinuousMultilinearMap.smul_apply,
    A.iteratedFDeriv_comp_right f x le_rfl]
  change a⁻¹ • (iteratedFDeriv ℝ b (vhop g 1) (a • x)) (fun i=>a • (u i).val)=_
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [smul_smul]

def jet (g a:ℝ) (u:Directions b) (x:S):=a⁻¹ • FixedShell.mark (vhop g 1) u (a • x)
theorem use_jet (g a:ℝ) (u:Directions b) (x:S):
    FixedShell.mark (base g a) u x=a^b • jet g a u x:=by
  rw [base_scale,jet,smul_smul,mul_comm]

theorem fourth (x:ℝ):(1+x)^4*exp (-(1/2*x^2))≤64:=by
  have d:(1+x)^2≤8*exp (x^2/4):=by nlinarith [Real.add_one_le_exp (x^2/4),sq_nonneg (1-x)]
  rw [show (1+x)^4=((1+x)^2)^2 by ring,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply (pow_le_pow_left₀ (sq_nonneg _) d 2).trans_eq
  rw [mul_pow,sq (exp _),←exp_add,show x^2/4+x^2/4=1/2*x^2 by ring];norm_num

theorem gaussian (x:S) {a:ℝ} (ha:a∈Ioc (0:ℝ) 1):
    exp (-(1/2*‖a • x‖^2))≤64/a^4*Grid.shell 4 x:=by
  have p:=ha.1
  have j:a*L x≤1+a*‖x‖:=by unfold L;rw [mul_add,mul_one];exact add_le_add ha.2 le_rfl
  rw [Grid.shell,rpow_neg (by positivity),rpow_ofNat,norm_smul,Real.norm_of_nonneg p.le]
  change _≤64/a^4*(L x^4)⁻¹
  have u:=L_pos x
  rw [←div_eq_mul_inv,div_div,le_div_iff₀ (by positivity),←mul_pow,mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) j 4) (exp_nonneg _)).trans
    (fourth _)

end Tower

end Model

end UV.OpticalMoment
