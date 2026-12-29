import UV.OpticalEndpointBundleTilt

/-! Pathwise photon payment raised to any finite power, jointly with the determinant. This includes zero angular momentum. -/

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

theorem count_meas : Measurable (fun p:M.Path=>(M.levelCount p:ℝ)) :=
  (measurable_of_countable (fun k:ℕ=>(k:ℝ))).comp M.level_m

theorem level_exp : Integrable (fun p=> exp ((M.levelCount p:ℝ)/4)) M.law := by
  have r:=((M.fixed_afford zero_le_one).add M.rough_afford).2.2 3 0
  have a:Integrable (fun p:M.Path=>(1+rough p)^3) M.law := by
    simpa only [zero_mul,Real.exp_zero,mul_one] using r.integrable (by norm_num)
  apply (a.add (M.fourth_spend_finite.const_mul (8*M.tipScale)⁻¹)).mono'
    ((M.count_meas.div_const _).exp.aestronglyMeasurable)
  filter_upwards [finite_ae M.ht,M.good] with p h hi
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  exact M.level_cost p h hi

theorem level_afford : M.Affordable (fun p=>(M.levelCount p:ℝ)) := by
  refine M.afford_raw M.count_meas (fun _=>by positivity) (fun n=>?_)
  apply (M.level_exp.const_mul (((2*n).factorial:ℝ)/(1/4:ℝ)^(2*n))).mono'
    (M.count_meas.pow_const _).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [one_div,div_eq_inv_mul,mul_one] using
    Gap.exp_power (2*n) (by norm_num : (0:ℝ)<1/4) (Nat.cast_nonneg (α:=ℝ) (M.levelCount p))

theorem holder_afford : M.Affordable holder := by
  have a:0<1-shrink:=sub_pos.mpr shrink_lt
  have b:=M.rough_afford.mul (M.fixed_afford (show 0≤(1-shrink)⁻¹ by positivity))
  simpa only [holder,Gap.chain,div_eq_mul_inv] using
    ((M.fixed_afford (by norm_num : (0:ℝ)≤2)).mul b).add M.rough_afford

def lightCost (p:M.Path) := M.fourRate p (M.levelCount p)

theorem light_afford : M.Affordable M.lightCost := by
  have a:=M.AC_pos
  have b:=M.AT_pos
  have c:=M.ht
  have d:=high_nn
  have x:=M.fixed_afford zero_le_one
  have y:=(M.level_afford.add x).mul (M.fixed_afford (show 0≤4*M.AT by positivity))
  have h:=x.add ((M.fixed_afford (show (0:ℝ)≤2 by norm_num)).mul M.holder_afford)
  have u:=(M.fixed_afford (show 0≤highC*M.T by positivity)).mul (h.pow 2)
  have v:=(M.fixed_afford (show (0:ℝ)≤3 by norm_num)).mul M.level_afford
  have e:=(M.fixed_afford (show (0:ℝ)≤50 by norm_num)).mul (v.pow 2)
  have q:=(M.fixed_afford (show 0≤2*π*M.AC by positivity)).mul M.B_afford
  unfold lightCost
  simpa only [fourRate,scalarRate,Nat.cast_mul,Nat.cast_ofNat] using
    y.add ((e.mul q).add (u.mul (M.fixed_afford (show 0≤2*M.AC by positivity))))

end Model

end UV.OpticalMoment
