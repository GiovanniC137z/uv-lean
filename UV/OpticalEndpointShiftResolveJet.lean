import UV.OpticalEndpointShiftResTerm

/-! The integral on a fixed list length recovers the alternating Dyson coefficient with one chosen orientation at the root. -/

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
variable {V:ℝ→ℂ}

theorem resolve_jet (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (small:2*|M.g|<M.m) (i:Bool) (n:ℕ) :
    (∫ t,∫ z,∫ y,M.resTerm V i t z y ∂M.slab ∂M.lengthLaw n ∂M.slab) =
      ∫ y,(-1/((n:ℂ)+2))*flipEntry i (V y)*M.jet V i y (n+1) (!i) y ∂M.slab := by
  letI:=M.length_finite small n
  have a (t:ℝ) : Integrable (fun x:Tape × ℝ=>M.resTerm V i t x.1 x.2)
      ((M.lengthLaw n).prod M.slab) := by
    refine Integrable.of_bound (M.res_m (V:=fun _=>V) (v.measurable.comp measurable_snd) i
      measurable_const measurable_fst measurable_snd).aestronglyMeasurable (|M.g| * ‖V t‖)
      (ae_of_all _ fun _=>M.res_b b ..)
  have d : Integrable (fun x:(ℝ × ℝ) × Tape=>M.resTerm V i x.1.1 x.2 x.1.2)
      ((M.slab.prod M.slab).prod (M.lengthLaw n)) := by
    refine Integrable.of_bound (M.res_m (V:=fun _=>V) (v.measurable.comp measurable_snd) i
      measurable_fst.fst measurable_snd measurable_fst.snd).aestronglyMeasurable
        (|M.g| * |M.g|) (ae_of_all _ fun x=>?_ )
    exact (M.res_b b ..).trans (mul_le_mul_of_nonneg_left (b _) (abs_nonneg _))
  have eq (t:ℝ) := integral_integral_swap (f:=M.resTerm V i t) (a t)
  simp_rw [eq]
  rw [integral_integral_swap (f:=fun t y=>∫ z,M.resTerm V i t z y ∂M.lengthLaw n) d.integral_prod_left]
  apply integral_congr_ae
  refine ae_of_all _ fun y=>?_
  dsimp only
  rw [M.jet_succ v b,Model.extend,←integral_const_mul]
  simp only [Bool.not_not,M.res_original v b]

end Model

end UV.OpticalMoment
