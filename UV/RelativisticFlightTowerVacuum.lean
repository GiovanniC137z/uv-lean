import UV.RelativisticFlightTowerRate

/-! The vacuum approaches one with an integrable bound. The estimate retains both internal sums in the Hilbert–Schmidt mass. -/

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
namespace Hop
variable (D:Hop)
variable (M:Model)

def sizeBound:=(D.C.ν.prod D.C.ν).real univ*D.price 0^2
theorem size_nn:0≤D.sizeBound:=mul_nonneg measureReal_nonneg (sq_nonneg _)

theorem square_price (x:S) (t:ℝ):blockBill (D.pair x) D.C.ν t≤D.sizeBound*Grid.shell 4 x:=by
  let K:=(D.pair x).atTime t
  refine (integral_mono (Magnetic.square_int _ K)
    (integrable_const (D.price 0^2*Grid.shell 4 x)) ?_).trans_eq ?_
  · intro z
    have h:=pow_le_pow_left₀ (norm_nonneg _) (D.link_bound x z.1 z.2) 2
    rw [mul_pow] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_left (by rw [sq];exact mul_le_of_le_one_right (Grid.shell_nn ..) (shell_le _)) (sq_nonneg _)
  rw [integral_const,smul_eq_mul,sizeBound,mul_assoc]

def budget:=M.slab.real univ*D.sizeBound
theorem budget_nn:0≤D.budget M:=mul_nonneg measureReal_nonneg D.size_nn

theorem paid (x:S):M.chargeCost (D.pair x) D.C.ν≤D.budget M*Grid.shell 4 x:=by
  refine (integral_mono (M.blockBill_int ..) (integrable_const _) (D.square_price x)).trans_eq ?_
  rw [integral_const,smul_eq_mul,budget,mul_assoc]

theorem small (x:S):M.chargeCost (D.pair x) D.C.ν≤D.budget M:=
  (D.paid M x).trans (mul_le_of_le_one_right (D.budget_nn M) (shell_le _))

def maxCost:=M.T*D.budget M
def clearance:=exp (D.maxCost M)*D.maxCost M
theorem clearance_nn:0≤D.clearance M:=
  mul_nonneg (exp_nonneg _) (mul_nonneg M.ht.le (D.budget_nn _))

theorem at_infinity (x:S):|D.Z M x-1|≤D.clearance M*Grid.shell 4 x:=by
  let a:=M.T*M.chargeCost (D.pair x) D.C.ν
  have v:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (exp_nonneg a)
  rw [←Real.exp_add,add_neg_cancel,exp_zero] at v
  have e:‖(D.terms M x).det-1‖≤exp a-1:=
    (D.rates M x).off_defect ..
  rw [D.zreal,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at e
  rw [clearance,mul_assoc]
  apply (e.trans (show exp a-1≤exp a*a by linarith)).trans
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (D.small M x) M.ht.le))
    ?_ (mul_nonneg M.ht.le (M.chargeCost_nn ..)) (exp_nonneg _)
  rw [maxCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.paid M x) M.ht.le

end Hop
end Tower
end Model
end UV.OpticalMoment
