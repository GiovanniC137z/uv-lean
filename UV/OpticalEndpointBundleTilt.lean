import UV.OpticalEndpointBundleAffordable
import UV.OpticalEndpointBundleStationary
import UV.OpticalEndpointGapYoung

/-! The dyadic level and the roughness have every finite moment. The optical additive cost still allows every real exponential tilt. -/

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

theorem optical_tilt (n:ℕ) (A:ℝ) :
    Integrable (fun p=>(1+M.B p)^n*exp (A*M.B p)) M.law := by
  obtain ⟨_,_,h⟩:=polynomial_moments M.E.cost M.ht n A
  apply (h neutralPreparedMode neutralPreparedMode).1.congr
  filter_upwards [M.reference 0,M.reference M.T] with p h k
  rw [volumePay,←read_norm,←read_norm,h,k,norm_one,one_mul,mul_one]
  rfl

theorem size_afford : M.Affordable M.size := by
  refine ⟨measurable_const.add M.B_m,M.size_nn,fun n A=>?_⟩
  apply (memLp_two_iff_integrable_sq
    ((((measurable_const (a:=(1:ℝ))).add M.B_m).pow_const n).mul
    ((measurable_const (a:=A)).mul M.B_m).exp).aestronglyMeasurable).mpr
  apply (M.optical_tilt (n*2) (2*A)).congr
  filter_upwards with p
  rw [mul_pow,pow_mul,←exp_nat_mul,Nat.cast_ofNat,mul_assoc]

theorem B_afford : M.Affordable M.B :=
  M.size_afford.below M.B_m fun p=>⟨M.B_nonneg p,M.size_B p⟩

theorem fixed_afford {c:ℝ} (h:0≤c) : M.Affordable (fun _=>c) := by
  refine ⟨measurable_const,fun _=>h,fun n A=>?_⟩
  simpa only [pow_zero,one_mul] using (M.size_afford.2.2 0 A).const_mul (c^n)

theorem afford_raw {f:M.Path→ℝ} (h:Measurable f) (nn:∀ p,0≤f p)
    (i:∀ n:ℕ,Integrable (fun p=> f p^(2*n)) M.law) : M.Affordable f := by
  refine ⟨h,nn,fun n A=>?_⟩
  apply (memLp_two_iff_integrable_sq
    (((h.pow_const n).mul (measurable_const.mul M.B_m).exp).aestronglyMeasurable)).mpr
  have x:MemLp (fun p=> f p^(n*2)) 2 M.law := by
    apply (memLp_two_iff_integrable_sq (h.pow_const _).aestronglyMeasurable).mpr
    simpa only [mul_comm 2 (n*2),pow_mul] using i (n*2)
  apply (x.integrable_mul (M.size_afford.2.2 0 (2*A))).congr
  filter_upwards with p
  rw [Pi.mul_apply,pow_zero,one_mul,pow_mul,mul_pow,←exp_nat_mul,Nat.cast_ofNat,mul_assoc]

theorem rough_afford : M.Affordable rough :=
  M.afford_raw rough_m rough_nn (rough_power M.ht)

end Model

end UV.OpticalMoment
