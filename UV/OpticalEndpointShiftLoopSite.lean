import UV.OpticalEndpointShiftCycleResolve
import UV.OpticalEndpointShiftResolveJet

/-! Reconstruction of the single-site logarithm from the two signed, opened cycle traces. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping
variable {V:ℝ→ℂ} {k:Site} {f:Cycle→ℂ}

theorem fixed_log (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (small:2*|M.g|<M.m)
    (n:ℕ) (h:Integrable f (M.atSite k (M.lengthLaw n)))
    (E:∀ i t z, f (i,t,k,z)=∫ y,M.resTerm V i t z y ∂M.slab) :
    (∫ z,f z ∂M.atSite k (M.lengthLaw n))=M.cyclicValue V n/((n:ℂ)+2) := by
  letI:=M.length_finite small n
  rw [M.site_trace h]
  simp_rw [E,M.resolve_jet v b small]
  have a (i:Bool) :
      Integrable (fun y=>(-1/((n:ℂ)+2))*flipEntry i (V y)*M.jet V i y (n+1) (!i) y) M.slab := by
    refine Integrable.of_bound (((flip_m v.measurable i).const_mul _).mul
      (M.loop_jet_m v _ _ _)).aestronglyMeasurable
        (‖(-1:ℂ)/((n:ℂ)+2)‖*|M.g| * (M.durationMass (n+1)).toReal) (ae_of_all _ fun y=>?_)
    simp only [norm_mul,flip_price]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (b y) (norm_nonneg _)) (M.jet_bound v b ..)
      (norm_nonneg _) (by positivity)
  rw [Fintype.sum_bool,←integral_add (a true) (a false),cyclicValue,←integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun y=>?_
  simp only [rooted,flipEntry,Bool.not_false,Bool.not_true,if_true,if_false,Bool.false_eq_true]
  ring

theorem site_log (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (small:2*|M.g|<M.m)
    (h:Integrable f (M.atSite k M.strings))
    (E:∀ i t z, f (i,t,k,z)=∫ y,M.resTerm V i t z y ∂M.slab) :
    (∫ z,f z ∂M.atSite k M.strings)=M.cycleLog V := by
  rw [M.lengths_resolved small] at h ⊢
  refine (hasSum_integral_measure h).unique ?_
  have r:=M.cycle_expansion v b small
  apply r.congr_fun
  exact fun n=>(M.fixed_log v b small n (h.mono_measure (Measure.le_sum _ n)) E)

end Model

end UV.OpticalMoment
