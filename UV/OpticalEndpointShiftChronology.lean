import UV.OpticalEndpointShiftOverlap

/-! The chronological sum of angular shifts is inside the square. All loops and all open lines appear in one Gaussian character. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


variable {ι:Type} [Fintype ι]

theorem clock_square (p:M.Path) (a τ:ι→ℝ) (h:∀ i,τ i∈Icc (0:ℝ) M.T) :
    (∫ t,(∑ i,futureMark (a i) (τ i) t)^2*(p.val t)⁻¹^8 ∂M.slab)=
      ‖∑ i,a i • M.afterHop p (τ i)‖^2/2 := by
  have d (t:ℝ) :
      (∑ i,futureMark (a i) (τ i) t)^2*(p.val t)⁻¹^8 =
       ∑ i,∑ k,M.costPair p (a i) (a k) (τ i) (τ k) t := by
    rw [sq,Finset.sum_mul_sum]
    simp only [costPair,Finset.sum_mul]
  simp only [d]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun k _=>
    M.costPair_int p (a i) (a k) (τ i) (τ k))),←real_inner_self_eq_norm_sq,sum_inner,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun k _=>M.costPair_int p (a i) (a k) (τ i) (τ k)),
    inner_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _=>M.costPair_total p _ _ (h i) (h k)

theorem final_lift (q:M.History) : M.liftAngle q M.T=0 := by
  rw [liftAngle,M.index_finish,sub_self]

theorem tail_read (p:M.Path) (θ:Theta) {t:ℝ} (h:t∈Icc (0:ℝ) M.T) :
    ∀ᵐ z ∂noise,M.liftAngle (M.plant p z θ) t=z (M.afterHop p t) := by
  filter_upwards [M.lift_read p θ (right_mem_Icc.mpr M.ht.le) h] with z e
  rwa [M.final_lift,sub_zero] at e

theorem chronological_character (p:M.Path) (θ:Theta) (a τ:ι→ℝ)
    (h:∀ i,τ i∈Icc (0:ℝ) M.T) :
    (∫ z,∏ i,carrierPhase (a i) (M.liftAngle (M.plant p z θ) (τ i)) ∂noise)=
    (exp (-(∫ t,(∑ i,futureMark (a i) (τ i) t)^2*(p.val t)⁻¹^8 ∂M.slab)):ℂ) := by
  rw [M.clock_square p a τ h,←lift_gaussian]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i=>M.tail_read p θ (h i))] with z e
  exact Finset.prod_congr rfl fun i _=>congrArg (carrierPhase _) (e i)

end Model

end UV.OpticalMoment
