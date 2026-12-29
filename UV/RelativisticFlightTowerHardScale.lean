import UV.RelativisticFlightTowerHardRow

/-! Extracting the summable three-dimensional power after integrating each photon frequency. The gap is solely the non-harmonic torus spacing. -/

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

def rate:=2*((π+2/M.d)*H M.d)
theorem rate_nn:0≤rate M:=by
  have p:=M.hd
  unfold rate H;positivity

theorem norm_pays (k:Site) (e:k≠0):
    (π/‖M.momentum k‖+2/‖M.momentum k‖^2)*L (M.momentum k)≤(π+2/M.d)*H M.d:=by
  let x:=‖M.momentum k‖
  have h:M.d≤x:=ordered_torus_gap M.hd M.gap e
  have g:=M.hd
  have a:=g.trans_le h
  have t:(1+x)/x≤H M.d:=by
    rw [add_div,div_self a.ne',one_div,add_comm]
    exact add_le_add le_rfl (inv_anti₀ g h)
  refine le_trans (b:=(π+2/x)*((1+x)/x)) ?_ (mul_le_mul
    (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) g h)) t
    (by positivity) (by positivity))
  change (π/x+2/x^2)*(1+x)≤_
  field_simp;exact le_of_eq (by ring)

theorem rescale (a:ℝ) (p:S):Grid.shell (3+2*a) p*L p=tail a p^2:=by
  change L p^(-(3+2*a))*L p=(L p^(-(1+a)))^2
  rw [←rpow_add_one (L_pos p).ne',←rpow_mul_natCast (L_pos p).le]
  congr 1;push_cast;ring

theorem row_price (a:ℝ) (k:Site):
    (∫⁻ x:ℝ,ENNReal.ofReal (cover M a (k,x)^2))≤
      ENNReal.ofReal (rate M*Grid.shell (3+2*a) (M.momentum k)):=by
  by_cases e:k=0
  · subst k;simp [discarded]
  have h:M.d≤‖M.momentum k‖:=ordered_torus_gap M.hd M.gap e
  refine (time_row M a k e).trans ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [←rescale,rate]
  convert mul_le_mul_of_nonneg_left (norm_pays M k e)
    (mul_nonneg (show (0:ℝ)≤2 by norm_num) (Grid.shell_nn (3+2*a) (M.momentum k))) using 1 <;> ring

end Visits
end Tower
end Model
end UV.OpticalMoment
