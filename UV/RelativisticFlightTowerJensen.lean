import UV.RelativisticFlightTowerDoubleSlab
import UV.RelativisticFlightTowerVacuum

/-! The dyadic lower bound needs only the common quadratic small-slab remainder. It does not assume a finite-dimensional internal Hamiltonian. -/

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
namespace Hop
variable (D:Hop) (M:Model) (x:S)

theorem first_loss {T:ℝ} (h:M.T≤T):
    1-D.Z M x≤(exp (T^2*D.sizeBound)*D.sizeBound)*M.T^2:=by
  have m:=M.ht
  have u:=D.size_nn
  have v:=le_abs_self (1-D.Z M x)
  rw [abs_sub_comm] at v
  refine (v.trans ((D.at_infinity M x).trans (mul_le_of_le_one_right
    (D.clearance_nn M) (shell_le _)))).trans ?_
  rw [clearance,maxCost,budget,M.slab_volume,←mul_assoc M.T M.T,←sq,mul_assoc _ D.sizeBound,
    mul_comm D.sizeBound (M.T^2)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ m.le h 2) u)) (by positivity)

theorem improve (T:ℝ) (n:ℕ) (h:M.T≤T):
    1-D.Z M x≤((exp (T^2*D.sizeBound)*D.sizeBound)*M.T^2)*(1/2:ℝ)^n:=by
  induction n generalizing M with
  | zero=>simpa using D.first_loss M x h
  | succ n ih=>
    have w:M.half.T=M.T/2:=rfl
    have p:=ih M.half (by rw [w];exact (half_le_self M.ht.le).trans h)
    rw [w] at p
    rw [pow_succ _ n]
    linarith [sq_nonneg (1-D.Z M.half x),D.twice M x]

theorem lower:1≤D.Z M x:=by
  have y:=tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  have t:=ge_of_tendsto' (y.const_mul ((exp (M.T^2*D.sizeBound)*D.sizeBound)*M.T^2))
    (fun n=>D.improve M x M.T n le_rfl)
  rwa [mul_zero,sub_nonpos] at t

end Hop
end Tower
end Model
end UV.OpticalMoment
