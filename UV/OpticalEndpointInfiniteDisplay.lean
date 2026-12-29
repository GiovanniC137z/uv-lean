import UV.OpticalEndpointInfiniteMinimumT
import UV.OpticalEndpointInfiniteMinimumS

/-! Both displayed envelopes with a single common constant and the actual minimum along this same path. -/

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


open ContinuousLoop

theorem high_envelopes {p : M.Path} (hp : M.inside p) :
    let C:=max (4*π/M.a^2) (2*π)
    ∃ d,M.lowerLength p d ∧ ∀ k : Spatial,1<‖k‖→
    ∀ s∈Icc (0:ℝ) M.T,∀ t∈Icc (0:ℝ) M.T,∀ u∈Icc (0:ℝ) M.T,∀ v∈Icc (0:ℝ) M.T,
    let f:=fun ν=>‖M.transverseWave (p.val t) ‖k‖ t ν * conj (M.transverseWave (p.val v) ‖k‖ v ν)‖
    let g:=M.instantaneousPair p s t u v k
    Integrable f ∧ Integrable g ∧
    (∫ ν,f ν+g ν)≤C*‖k‖⁻¹^3*exp (-(d*‖k‖))+
      C*‖k‖⁻¹^2*∫ w,M.window p k w ∂M.slab := by
  intro C
  obtain ⟨d,b⟩:=M.depth_minimum p
  refine ⟨d,b,?_⟩
  intro k hk s hs t ht u hu v hv f g
  obtain ⟨i,x⟩:=M.transverse_display hp b ht hv hk
  obtain ⟨j,y⟩:=M.scalar_display p k hs ht hu hv
  refine ⟨i,j,?_⟩
  rw [integral_add i j]
  exact add_le_add (x.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (exp_nonneg _)))
    (y.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (integral_nonneg fun _=>exp_nonneg _)))

end Model

end UV.OpticalMoment
