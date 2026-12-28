import UV.OpticalEndpointOrderedPrimitive
import UV.ContinueTwoBandFourierLink

/-! Unfolding the physical torus at every marked hop. The unit-vector directions and the independent Wilson fractions are retained when passing to the spatial Fourier variables. -/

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


theorem complex_cells {f:Spatial→ℂ} (h:Integrable f) :
    (∫ x,∑' n,f (x+M.cover n) ∂M.cellLaw)=∫ x,f x := by
  have i (n:LiftIndex) : Integrable (fun x=>f (x+M.cover n)) M.cellLaw :=
    ((measurePreserving_add_right volume _).integrable_comp_of_integrable h).integrableOn
  have l:=twoBand_torus_cell_integrals_hasSum (M.period_pos 0) (M.period_pos 1) (M.period_pos 2) h.norm
  apply (hasSum_integral_of_summable_integral_norm i l.summable).unique
  rw [Complex.hasSum_iff]
  constructor
  · have r:=twoBand_torus_cell_integrals_hasSum (M.period_pos 0) (M.period_pos 1) (M.period_pos 2) h.re
    change HasSum (fun n=>RCLike.re (∫ x,f (x+M.cover n) ∂M.cellLaw)) (RCLike.re (∫ x,f x))
    simp_rw [←integral_re h,←integral_re (i _)]
    exact r
  · have r:=twoBand_torus_cell_integrals_hasSum (M.period_pos 0) (M.period_pos 1) (M.period_pos 2) h.im
    change HasSum (fun n=>RCLike.im (∫ x,f (x+M.cover n) ∂M.cellLaw)) (RCLike.im (∫ x,f x))
    simp_rw [←integral_im h,←integral_im (i _)]
    exact r

theorem lifted_integral {f:Spatial→ℂ} (h:Integrable f) (x:Spatial) :
    (∫ y,∑' n,f (M.cord x y n) ∂M.cellLaw)=∫ z,f z := by
  have e (y:Spatial) (n:LiftIndex):M.cord x y n=y+M.cover n+ -x:=by unfold cord;abel
  simp_rw [e]
  rw [M.complex_cells (f:=fun y=>f (y+ -x))
    ((measurePreserving_add_right volume _).integrable_comp_of_integrable h),integral_add_right_eq_self]

theorem marked_cell (p:M.Path) (t:ℝ) (x:Spatial) {d:ℕ} (u:Fin d→UnitVector Spatial)
    (b:Spatial) (q:Fin d→Spatial) (k:Site) :
    (∫ y,∑' n,twoBandFourierLinkKernel M.g (M.lapseAt p t) u b q (M.momentum k)
      (M.cord x y n) ∂M.cellLaw)=
    (twoBandGaussianWilsonMark M.g (M.lapseAt p t) u b q (M.momentum k):ℂ) := by
  rw [M.lifted_integral (twoBand_fourier_link_kernel_integrable M.g (M.lapseAt_pos p t) u b q _),
    twoBand_fourier_link_eq_gaussian_wilson_mark M.g (M.lapseAt_pos p t)]

end Model

end UV.OpticalMoment
