import UV.OpticalEndpointArbitrarySpread

/-! The periodized envelope at four times the original heat length. Its supremum has the same optical power. -/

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


open AllStrength
theorem broad_images :
    ∃ C:ℝ,0≤C ∧ ∀ r∈Ioc (0:ℝ) 1,∀ x∈M.cell,∀ y∈M.cell,
      M.images (4*M.spread r) x y≤C*(M.pulse r)⁻¹^3 := by
  let B:Model:={M with κ:=(4*√M.κ)^2,hk:=by have:=M.hk; positivity}
  obtain ⟨C,a,b⟩:=B.fixed_images
  refine ⟨C,a,fun r hr x hx y hy=>?_⟩
  have hb:M.images (4*√M.κ) x y≤C:=by
    have h:=b x hx y hy
    dsimp only [B] at h
    rwa [Real.sqrt_sq (by positivity:0≤4*√M.κ)] at h
  rw [mul_comm C]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by unfold pulse;positivity))
  change (∑' k,M.liftedDensity _ x y k)≤_*(∑' k,M.liftedDensity _ x y k)
  rw [←tsum_mul_left]
  refine (M.lifted_sum (mul_pos (by norm_num) (M.spread_pos hr.1)) x y).tsum_le_tsum
    (fun k=>?_) ((M.lifted_sum (mul_pos (by norm_num) (sqrt_pos.mpr M.hk)) x y).mul_left _)
  unfold liftedDensity spread
  rw [←mul_assoc]
  exact heat_scale (M.pulse_pos hr.1) (M.comparison hr).2.2 _

end Model

end UV.OpticalMoment
