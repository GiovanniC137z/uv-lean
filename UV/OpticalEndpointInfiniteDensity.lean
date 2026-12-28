import UV.OpticalEndpointInfinitePaid
import UV.OpticalEndpointCircleCoordinates
import UV.OpticalEndpointCircleHalfCost

/-! Conditional estimates are stable under products on one and the same radial and angular path. Only the independent diagram coordinates are duplicated. -/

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

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z}

def controlled (μ : Measure Y) (F : M.History × Y→ℂ) : Prop :=
  Measurable F ∧ ∃ P : Power, ∀ q : M.History, M.inside q.1 →
    (∫⁻ y,‖F (q,y)‖ₑ ∂μ)≤M.widened.pay P q.1

theorem fixed_density (μ : Measure Y) [IsFiniteMeasure μ] {F : M.History × Y→ℂ}
    (h : Measurable F) {c : ℝ} (nc : 0≤c) (b : ∀ q : M.History × Y, M.inside q.1.1 → ‖F q‖≤c) :
    M.controlled μ F := by
  refine ⟨h,Power.const (c*μ.real univ) (by positivity),?_⟩
  intro q hq
  refine (lintegral_mono (g:=fun _=>ENNReal.ofReal c) fun y=>?_).trans_eq ?_
  · rw [←ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (b _ hq)
  · rw [pay_const,lintegral_const,ENNReal.ofReal_mul nc,Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ univ)]

theorem density_pair [SFinite ν] {F : M.History × Y→ℂ} {G : M.History × Z→ℂ}
    (f : M.controlled μ F) (g : M.controlled ν G) :
    M.controlled (μ.prod ν)
      (fun q : M.History × Y × Z=>F (q.1,q.2.1)*G (q.1,q.2.2)) := by
  obtain ⟨m,P,b⟩:=f
  obtain ⟨o,Q,a⟩:=g
  refine ⟨(m.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (o.comp (measurable_fst.prodMk measurable_snd.snd)),P.times Q,?_⟩
  intro q hq
  rw [pay_times]
  simp only [enorm_mul]
  have hm : Measurable (fun y=>‖F (q,y)‖ₑ) := (m.comp (measurable_prodMk_left (x:=q))).enorm
  have ho : Measurable (fun z=>‖G (q,z)‖ₑ) := (o.comp (measurable_prodMk_left (x:=q))).enorm
  rw [lintegral_prod_mul hm.aemeasurable ho.aemeasurable]
  exact mul_le_mul' (b q hq) (a q hq)

theorem density_sum {F G : M.History × Y→ℂ}
    (f : M.controlled μ F) (g : M.controlled μ G) :
    M.controlled μ (fun q=>F q+G q) := by
  obtain ⟨m,P,b⟩:=f
  obtain ⟨o,Q,a⟩:=g
  refine ⟨m.add o,(Power.const 2 (by norm_num)).times (P.cover Q),?_⟩
  intro q hq
  have h:=M.widened.pay_cover P Q q.1
  refine (lintegral_mono (fun y=>enorm_add_le (F (q,y)) (G (q,y)))).trans ?_
  have hm : Measurable (fun y=>‖F (q,y)‖ₑ) := (m.comp (measurable_prodMk_left (x:=q))).enorm
  rw [lintegral_add_left hm,
    pay_times,pay_const,ENNReal.ofReal_ofNat,two_mul]
  exact add_le_add ((b q hq).trans h.1) ((a q hq).trans h.2)

end Model

end UV.OpticalMoment
