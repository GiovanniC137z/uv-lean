import UV.OpticalEndpointCircleAxial
import UV.OpticalEndpointCirclePieces

/-! Separation of the two noises conditional on one center angle. The angle is translated only once, simultaneously for all visits of both halves. -/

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

def twin (q : M.History) := (M.segment false q,M.segment true q)
theorem twin_m : Measurable M.twin := (M.segment_m _).prodMk (M.segment_m _)

def paint (p : M.Path) (v : Curve × Curve) (θ : Theta) : M.half.History × M.half.History :=
  ((M.cut false p,v.1,θ),(M.cut true p,v.2,θ))

theorem paint_m (p : M.Path) : Measurable (Function.uncurry (M.paint p)) :=
  (measurable_const.prodMk (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd))

def pivot (p : M.Path) (z : Noise) : Theta :=
  ((stretch (M.clock p M.T) z (M.index p M.half.T) - stretch (M.clock p M.T) z 1 : ℝ) : Theta)

theorem actual_frame (p : M.Path) (z : Noise) (θ : Theta) (r : Bool) :
    M.frame r (M.plant p z θ)=CircleClock.side (M.timer p false) (M.timer p true) r
      (stretch (M.timer p false+M.timer p true) z) := by
  apply ContinuousMap.ext
  intro u
  rw [M.timer_sum]
  change anchored (stretch (M.clock p M.T) z) _ - anchored (stretch (M.clock p M.T) z) _=_
  simp only [anchored,ContinuousMap.sub_apply,ContinuousMap.const_apply,sub_sub_sub_cancel_right]
  rfl

theorem planted (p : M.Path) (z : Noise) (θ : Theta) :
    M.twin (M.plant p z θ)=M.paint p (both (M.timer p false) (M.timer p true)
      (stretch (M.timer p false+M.timer p true) z)) (θ+M.pivot p z) := by
  simp only [twin,segment,M.actual_frame,M.plant_angle]
  rfl

def twinsWith (θ : Theta) (p : Duo M.T) (z : Noise × Noise) :=
  (M.plant p.1 z.1 θ,M.plant p.2 z.2 θ)

theorem twins_m (θ : Theta) : Measurable (Function.uncurry (M.twinsWith θ)) :=
  ((M.plant_m θ).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((M.plant_m θ).comp (measurable_fst.snd.prodMk measurable_snd.snd))

theorem pair_tilt (p : M.Path) {f : M.half.History × M.half.History→ℝ≥0∞} (m : Measurable f) :
    (∫⁻ z,∫⁻ θ,f (M.twin (M.plant p z θ)) ∂haar ∂noise) =
    ∫⁻ θ, ∫⁻ z, f (M.half.twinsWith θ (pair M.ht p) z) ∂noise.prod noise ∂haar := by
  let a := M.timer p false
  let b := M.timer p true
  let w (z : Noise) := both a b (stretch (a+b) z)
  let g (v : Curve × Curve) (θ : Theta) := f (M.paint p v θ)
  have mg : Measurable (Function.uncurry g) := m.comp (M.paint_m p)
  have mw : Measurable w := (both_c a b).measurable.comp (stretch_fixed _)
  have e (z : Noise) : (∫⁻ θ,f (M.twin (M.plant p z θ)) ∂haar) =
      ∫⁻ θ,g (w z) θ ∂haar := by
    simp only [M.planted]
    exact lintegral_add_right_eq_self (μ:=haar) (g (w z)) _
  simp_rw [e]
  have m' : Measurable (fun v=>∫⁻ θ,g v θ ∂haar) := mg.lintegral_prod_right'
  let L (z : Noise × Noise) := (anchored (stretch a z.1),anchored (stretch b z.2))
  have h : noise.map w=(noise.prod noise).map L :=
    CircleClock.split (M.timer_pos p false) (M.timer_pos p true)
  have ml : Measurable L := (anchored_c.measurable.comp ((stretch_fixed a).comp measurable_fst)).prodMk
    (anchored_c.measurable.comp ((stretch_fixed b).comp measurable_snd))
  rw [←lintegral_map m' mw,h,lintegral_map m' ml]
  exact lintegral_lintegral_swap (f:=fun z θ=>g (L z) θ)
    (mg.comp ((ml.comp measurable_fst).prodMk measurable_snd)).aemeasurable

end Model

end UV.OpticalMoment
