import UV.OpticalEndpointInfiniteMinimum

/-! The second high-momentum summand, directly from the two actual primitive intervals in either order. They need not be disjoint. -/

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

def window (p : M.Path) (k : Spatial) (s : ℝ) := exp (-2*M.aperture p s*‖k‖)

theorem window_bound (p : M.Path) (k : Spatial) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) M.T) (ht : t∈Icc (0:ℝ) M.T) :
    (∫ u in uIoc s t,M.window p k u)≤∫ u,M.window p k u ∂M.slab := by
  have i : Integrable (M.window p k) M.slab := by
    have m : Measurable (M.window p k) :=
      (((measurable_const.mul (M.aperture_m p)).mul_const _)).exp
    apply Integrable.of_bound m.aestronglyMeasurable 1
    filter_upwards with u
    unfold window
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (M.width_nn _)) (norm_nonneg _))
  exact setIntegral_mono_set i (ae_of_all _ fun _=>exp_nonneg _)
    (Filter.Eventually.of_forall fun _ h=>Ioc_subset_Ioc (le_min hs.1 ht.1) (max_le hs.2 ht.2) h)

def instantaneousPair (p : M.Path) (s t u v : ℝ) (k : Spatial) (ν : ℝ) :=
  ‖k‖⁻¹^2*‖scalarEnd (M.aperture p) s t ν k * scalarEnd (M.aperture p) u v (-ν) (-k)‖

theorem scalar_display (p : M.Path) (k : Spatial) {s t u v : ℝ}
    (hs : s∈Icc (0:ℝ) M.T) (ht : t∈Icc (0:ℝ) M.T)
    (hu : u∈Icc (0:ℝ) M.T) (hv : v∈Icc (0:ℝ) M.T) :
    Integrable (M.instantaneousPair p s t u v k) ∧
      (∫ ν,M.instantaneousPair p s t u v k ν)≤2*π*‖k‖⁻¹^2*∫ t,M.window p k t ∂M.slab := by
  obtain ⟨i,b⟩:=coulomb_interval_pair (M.aperture p) (M.aperture_m p)
    (fun _=>M.width_nn _) s t u v k
  refine ⟨i.const_mul _,?_⟩
  unfold instantaneousPair
  rw [integral_const_mul]
  have a:=b.trans (mul_le_mul_of_nonneg_left
    (add_le_add (M.window_bound p k hs ht) (M.window_bound p k hu hv)) pi_pos.le)
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg ‖k‖⁻¹)).trans_eq (by ring)

end Model

end UV.OpticalMoment
