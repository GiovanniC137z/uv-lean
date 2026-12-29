import UV.OpticalEndpointBundleReserve
import UV.OpticalEndpointHopCoulomb
import UV.OpticalEndpointOrderedDirected

/-! The sublinear optical readout has a relative modulus controlled by the smaller radius. Half of the exponential damping absorbs the cost of the chord momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping Hopping.Window Gap Magnetic

theorem gamma_small : M.E.γ≤1 := by
  have a:=M.E.ha
  have z:(3+2*(M.E.b:ℝ))*M.E.α/2<2:=M.E.sub
  have u:M.E.γ≤M.E.α/2:=M.E.close
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) M.E.b) a.le]

theorem width_mono {r s:ℝ} (b:0<r) (l:r≤s) : M.width r≤M.width s := by
  rw [width,width,abs_of_pos b,abs_of_pos (b.trans_le l)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow b.le l M.E.hg.le) M.ha.le

theorem width_low {r:ℝ} (b:0<r) (h:r≤1) : M.a*r≤M.width r := by
  rw [width,abs_of_pos b]
  exact mul_le_mul_of_nonneg_left (by simpa using rpow_le_rpow_of_exponent_ge b h M.gamma_small) M.ha.le

theorem width_slope {r s:ℝ} (b:0<r) (l:r≤s) :
    M.width s-M.width r≤M.width r*r⁻¹*(s-r) := by
  have e:(s/r)^M.E.γ≤s/r:=by
    simpa using rpow_le_rpow_of_exponent_le ((one_le_div b).mpr l) M.gamma_small
  rw [div_rpow (b.trans_le l).le b.le] at e
  have p:=M.ha
  rw [div_le_div_iff₀ (rpow_pos_of_pos b M.E.γ) b] at e
  rw [width,width,abs_of_pos b,abs_of_pos (b.trans_le l)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left e p.le]

theorem cap_change {r s w x:ℝ} (a:0<w) (c:w≤r) (l:r≤s) (h:w≤1) (d:0≤x) :
    |exp (-(M.width r*x))-exp (-(M.width s*x))|≤
       2*w⁻¹*exp (-(M.a*w/2*x))*|r-s| := by
  have b:=a.trans_le c
  have m:=M.width_pos b
  have n:=M.width_mono b l
  have t:=(M.width_low a h).trans (M.width_mono a c)
  refine (exp_change le_rfl (mul_le_mul_of_nonneg_right n d)).trans ?_
  rw [←sub_mul,abs_mul,abs_of_nonneg d,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr n),
    abs_sub_comm r,abs_of_nonneg (sub_nonneg.mpr l)]
  have q:0≤s-r:=sub_nonneg.mpr l
  calc
    _≤exp (-(M.width r*x))*(M.width r*r⁻¹*(s-r)*x):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (M.width_slope b l) d) (exp_nonneg _)
    _=exp (-(M.width r*x))*x*(M.width r*r⁻¹*(s-r)):=by ring
    _≤2*(M.width r)⁻¹*exp (-(M.width r/2*x))*(M.width r*r⁻¹*(s-r)):=
      mul_le_mul_of_nonneg_right (absorb_frequency m) (by positivity)
    _=2*r⁻¹*exp (-(M.width r/2*x))*(s-r):=by field_simp
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ b a).mpr c) zero_le_two)
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) d)))
      (exp_nonneg _) (by positivity)) q

end Model

end UV.OpticalMoment
