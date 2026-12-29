import UV.OpticalEndpointBundleTip

/-! A pointwise inverse-radius bound paid by the ordinary stationary occupation law and the random modulus. -/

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


open Gap UV.NeutralTipCharge UV.OpticalCurrentCone

theorem peak_spend {p:M.Path} (hp:Gap.envelope p≠⊤) (hi:M.inside p) :
    16*M.tipScale*peak p ≤ (1+rough p)^3*M.fourthSpend p := by
  obtain ⟨t,h,e,_⟩:=least_attained M.ht p
  obtain ⟨n,k,hk,l,u⟩:=M.small_tip p hp (e.trans_le (hi _ h))
  have a:=grid_mem M.ht (Nat.le_of_lt hk)
  have z:=grid_mem M.ht (Nat.succ_le_of_lt hk)
  have i:=step_pos M.ht n
  have d : grid M.T n k ≤ grid M.T n (k+1) := sub_nonneg.mp (by rw [grid_length];exact i.le)
  have w:=least_pos M.ht p
  have o:=widthScale_pos
  have r:=shrink_pos
  have b₀ := M.fourth_int p (left_mem_Icc.mpr M.ht.le) (right_mem_Icc.mpr M.ht.le)
  have y := intervalIntegral.integral_mono_interval a.1 d z.2 (ae_of_all _ fun _=>by positivity) b₀
  have x := intervalIntegral.integral_mono_on d
    (intervalIntegrable_const (c:=((2*least p)⁻¹)^4) enorm_ne_top) (M.fourth_int p a z)
    (fun t ht=>pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (by positivity)
      (p.property t ⟨a.1.trans ht.1,ht.2.trans z.2⟩)).mpr (u t ht)) _)
  rw [intervalIntegral.integral_const,smul_eq_mul,grid_length,step] at x

  have q:=rough_nn p
  have g:=M.ht
  rw [← div_le_iff₀' (by positivity : (0:ℝ)<(1+rough p)^3)]
  refine le_trans ?_ (x.trans y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 3) g.le) (by positivity))
  unfold peak tipScale
  apply le_of_eq
  field_simp
  ring

end Model

end UV.OpticalMoment
