import UV.OpticalEndpointGapYoung
import UV.OpticalEndpointGapClock
import UV.OpticalEndpointGapGaussian

/-! A quantitative absorption estimate at the exact (1,1) exponents. The uncalibrated spinor costs r^(-5/2), which is controlled here by the r^(-8) clock, not by the neutral form bound. -/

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
variable (M : Model false)
open Gap

open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm

theorem moving_B_m : Measurable M.B :=
  UV.OpticalPairVolume.path_occupation_measurable M.ht.le M.E.rate_m

theorem clock_end_m : Measurable (fun p:M.Path=>M.clock p M.T) :=
  M.clock_m.comp (f:=fun p:M.Path=>(p,M.T)) (measurable_id.prodMk measurable_const)

theorem moving_readout {r:ℝ} (hr:0<r) :
    M.pulse r^2=r ∧ M.width r=M.a*r := by
  simp only [pulse,width,abs_of_pos hr,show M.E.α=1 from M.E.sub,show M.E.γ=1 from M.E.close,
    ←sqrt_eq_rpow,sq_sqrt hr.le,rpow_one,and_self]

theorem exact_rate {r:ℝ} (hr:r∈Ioc (0:ℝ) 1) : M.E.rate r≤4*r⁻¹^4 := by
  have w {s:ℝ} (b:s≤4) : r^(-s)≤r⁻¹^4 := by
    apply (rpow_le_rpow_of_exponent_ge hr.1 hr.2 (neg_le_neg b)).trans_eq
    rw [rpow_neg hr.1.le,inv_pow,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast]
  rw [M.E.rate_formula hr.1]
  have a : 1≤r⁻¹^4 := by simpa using w (show (0:ℝ)≤4 by norm_num)
  have d:M.E.detPower≤4 := by
    unfold Exponents.detPower
    rw [show M.E.α=1 from M.E.sub]
    rcases M.E.slots with z|z <;> norm_num [z]
  have t : (M.E.b:ℝ)*M.E.α≤4 := by
    rw [show M.E.α=1 from M.E.sub]
    rcases M.E.slots with z|z <;> norm_num [z]
  have g:M.E.γ≤4:=by rw [show M.E.γ=1 from M.E.close];norm_num
  linarith only [a,w d,w t,w g]

theorem clock_spend (A:ℝ) {ε:ℝ} (he:0<ε) (p:M.Path) (hi:M.inside p) :
    A*M.B p≤M.T*(4*|A|^2/ε)+ε*M.clock p M.T := by
  have i:IntervalIntegrable (fun t=>(p.val t)⁻¹^8) volume 0 M.T:=
    M.speed_int p (left_mem_Icc.mpr M.ht.le) (right_mem_Icc.mpr M.ht.le)
  apply (mul_le_mul_of_nonneg_right (le_abs_self A) (M.B_nonneg p)).trans
  have b:=intervalIntegral.integral_mono_on M.ht.le
    (((M.E.rate_c p).intervalIntegrable_of_Icc M.ht.le).const_mul |A|)
    ((intervalIntegrable_const (c:=4*|A|^2/ε) enorm_ne_top).add (i.const_mul ε))
  rw [intervalIntegral.integral_add (intervalIntegrable_const enorm_ne_top) (i.const_mul ε),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at b
  apply b
  intro t h
  refine (mul_le_mul_of_nonneg_left (M.exact_rate ⟨p.property t h,hi t h⟩)
    (abs_nonneg A)).trans ?_
  exact absorb_quarter |A| (p.val t)⁻¹ he

end Model

end UV.OpticalMoment
