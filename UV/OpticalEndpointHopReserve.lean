import UV.OpticalEndpointHopPolynomial

/-! The dyadic increment norm and the reciprocal minimum are controlled with any positive centrifugal coefficient. Hence every fixed power of the joint photon charge is allowed. -/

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
open Hopping
open Gap Hopping.Window

theorem peak_control : M.Controlled Gap.peak := by
  refine M.size_control.below peak_m fun p=>⟨(peak_pos M.ht p).le,?_⟩
  have a:=M.B_nonneg p
  change peak p≤1+M.B p+peak p^2
  nlinarith [sq_nonneg (peak p-1)]

theorem rough_two (n:ℕ) : MemLp (fun p:M.Path=>rough p^n) 2 M.law := by
  apply (memLp_two_iff_integrable_sq (rough_m.pow_const n).aestronglyMeasurable).mpr
  simpa only [mul_comm 2 n,pow_mul] using rough_power M.ht n

theorem rough_control : M.Controlled Gap.rough := by
  refine ⟨rough_m,rough_nn,fun n A D ε he=>?_⟩
  apply (memLp_two_iff_integrable_sq
    (((rough_m.pow_const n).mul (M.ledger_m A D ε).exp).aestronglyMeasurable)).mpr
  apply ((M.rough_two (n*2)).integrable_mul
    (M.control_two (show 0<2*ε by positivity) (2*A) (2*D) 0)).congr
  filter_upwards with p
  rw [Pi.mul_apply,control,pow_zero,one_mul,pow_mul,mul_pow,←exp_nat_mul]
  congr 2
  unfold ledger
  push_cast
  ring

theorem holder_control : M.Controlled holder := by
  have a:0<1-shrink:=sub_pos.mpr shrink_lt
  have b:=M.rough_control.mul (M.const_control (show 0≤(1-shrink)⁻¹ by positivity))
  simpa only [holder,Gap.chain,div_eq_mul_inv] using
    ((M.const_control (by norm_num : (0:ℝ)≤2)).mul b).add M.rough_control

theorem peakPrice_control : M.Controlled M.peakPrice :=
  (M.const_control zero_le_one).add
    (((M.const_control (by norm_num : (0:ℝ)≤2)).mul M.peak_control).mul M.holder_control)

theorem radiation_control : M.Controlled M.radiationPrice := by
  have a:=((M.const_control (mul_nonneg maximal_nn M.ht.le)).mul (M.peakPrice_control.pow 2)).mul
    ((M.const_control (mul_nonneg (by norm_num : (0:ℝ)≤2) M.AC_pos.le)).mul M.peak_control)
  have b:=(M.const_control M.AT_pos.le).mul (M.peak_control.pow 3)
  exact (((M.const_control zero_le_one).add (M.price_control M.lineCost)).add a).add b

end Model

end UV.OpticalMoment
