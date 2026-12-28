import UV.OpticalEndpointCircleTransfer

/-! Joint absolute bound on the physical history space. Auxiliary chord variables are integrated once, independently of the polar trajectory. -/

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

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {n : ℕ} {a b : List (Fin n)} {ν : Measure Y}

abbrev PolarInput (X Y : Type) (n : ℕ) := M.History × X × Modes4 n × Y
abbrev polarLaw (n : ℕ) (μ : Measure X) (ν : Measure Y) :=
  M.geometry.prod (μ.prod (carriers n ν))

def live (q : M.PolarInput X Y n) : M.Base (Aug X) n × Y :=
  ((q.1.1,(q.1.2,q.2.1),q.2.2.1),q.2.2.2)
theorem live_m : Measurable (M.live (X:=X) (Y:=Y) (n:=n)) :=
  (measurable_fst.fst.prodMk ((measurable_fst.snd.prodMk measurable_snd.fst).prodMk
    measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem live_history (q : M.PolarInput X Y n) : M.shared (M.live q).1=q.1 := rfl

variable (l : ℤ) (N : ℕ)

def insertion (F : M.Base (Aug X) n × Y→ℂ) (v w : State) (q : M.PolarInput X Y n) :=
  M.kernelAt l N v w q.1 * F (M.live q)
theorem insertion_m {F : M.Base (Aug X) n × Y→ℂ} (m : Measurable F) (v w : State) :
    Measurable (M.insertion l N F v w) :=
  ((M.kernelAt_m l N v w).comp measurable_fst).mul (m.comp M.live_m)

theorem insertion_cost {F : M.Base (Aug X) n × Y→ℂ} (h : M.Diagram a b ν F)
    (u : exactList a) (z : exactList b) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State,
      (∫⁻ q,‖M.insertion l N F v w q‖ₑ ∂M.polarLaw n μ ν)≤ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  obtain ⟨P,r⟩:=M.paired_cost h u z
  obtain ⟨C,_,c⟩:=M.kernelAt_bound l N
  obtain ⟨D,e,d⟩:=M.total_cost P C
  refine ⟨μ.real univ*D,mul_nonneg measureReal_nonneg e,fun v w=>?_⟩
  refine (lintegral_prod_le _).trans ?_
  calc
    _ ≤ ∫⁻ q,(M.mass v w q*M.toll P C q.1)*μ univ ∂M.geometry := by
      apply lintegral_mono_ae
      filter_upwards [M.good_geo] with q hq
      refine (lintegral_prod_le _).trans ?_
      rw [←lintegral_const]
      apply lintegral_mono
      intro x
      simp only [insertion,enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top,toll,←mul_assoc]
      exact mul_le_mul' (c v w q hq) (r _ hq (q.2,x))
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ (measure_ne_top μ univ)]
      refine (mul_le_mul' (d v w) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ),← ENNReal.ofReal_mul (by positivity)]
      unfold Measure.real
      congr 1
      ring

theorem angular_graph [SFinite ν] {F : M.Base (Aug X) n × Y→ℂ} (h : M.Graph (Aug X) n a b ν F)
    (u : exactList a) (z : exactList b) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State,
      Integrable (M.insertion l N F v w) (M.polarLaw n μ ν) ∧
      (∫ q,‖M.insertion l N F v w q‖ ∂M.polarLaw n μ ν)≤‖v‖*(D*‖w‖) := by
  have j:=M.graph_rule h
  obtain ⟨D,e,b⟩:=M.insertion_cost l N j u z μ
  refine ⟨D,e,fun v w=>?_⟩
  have i : Integrable (M.insertion l N F v w) (M.polarLaw n μ ν) :=
    ⟨(M.insertion_m l N j.1 v w).aestronglyMeasurable,(b v w).trans_lt ENNReal.ofReal_lt_top⟩
  have q:=b v w
  rw [←ofReal_integral_norm_eq_lintegral_enorm i,ENNReal.ofReal_le_ofReal_iff (by positivity)] at q
  exact ⟨i,q⟩

end Model

end UV.OpticalMoment
