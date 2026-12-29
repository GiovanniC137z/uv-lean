import UV.OpticalEndpointInfiniteMark

/-! Joint measurability of normalized continuum amplitudes, including the moving primitive at an arbitrary spatial momentum. -/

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

variable {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {t : Ω→ℝ} {k : Ω→Spatial} {ν : Ω→ℝ}

theorem moving_primitive_m (hp : Measurable p) (ht : Measurable t) (hk : Measurable k)
    (hn : Measurable ν) :
    Measurable (fun a=>scalarEnd (M.aperture (p a)) 0 (t a) (ν a) (k a)) := by
  unfold scalarEnd intervalAmplitude
  apply Flow.moving_integral measurable_const ht
  have b:= M.eval_m (hp.comp (measurable_fst (β:=ℝ))) measurable_snd
  exact (Complex.continuous_ofReal.measurable.comp
    (((M.width_meas.comp b).neg.mul (hk.norm.comp measurable_fst)).exp)).mul
      (wave_m (hn.comp measurable_fst) measurable_snd)

theorem view_m (hp : Measurable p) (ht : Measurable t) (hk : Measurable k) (hn : Measurable ν)
    (h : ℝ) (s a e : Bool) :
    Measurable (fun x=>M.viewEnd h s a e (p x) (t x) (k x) (ν x)) := by
  have b:=M.eval_m hp ht
  have m:=hk.norm
  have u:=(unit_end_m h s).comp m
  have d : MeasurableSet {x | s=true ∨ 1<‖k x‖} :=
    (MeasurableSet.const (s=true)).union (measurableSet_lt measurable_const m)
  have z : Measurable (fun x=>M.branchEnd h s a (p x) (t x) (k x) (ν x)) := by
    cases a
    · have y : Measurable (fun x=>scalarGain s ‖k x‖) :=
        Measurable.ite d measurable_const m
      exact (Complex.continuous_ofReal.measurable.comp ((y.div m).div u)).mul
        (M.moving_primitive_m hp ht hk hn)
    · have l:=continuous_sqrt.measurable.comp ((hn.pow_const (2:ℕ)).add (m.pow_const (2:ℕ)))
      have y : Measurable (fun x=>gain s ‖k x‖ (ν x)) :=
        Measurable.ite d measurable_const (measurable_const.min l)
      have r:=((b.pow_const h).mul (M.pulse_cont.measurable.comp b)).mul
        (((M.width_meas.comp b).mul m).neg.exp)
      exact (Complex.continuous_ofReal.measurable.comp ((r.mul (y.mul l.inv)).div u)).mul
        (wave_m hn ht)
  cases e
  · exact z
  · exact continuous_star.measurable.comp z

end Model

end UV.OpticalMoment
