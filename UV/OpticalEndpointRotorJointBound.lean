import UV.OpticalEndpointRotorTransfer
import UV.OpticalEndpointCircleJoint

/-! A single static holonomy at all translated vertices and on the background determinant. The common bound is independent of the support of the twist. -/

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

variable (l : ℤ) (N : ℕ) (y : X→Spatial)

def twisted (F : M.Base (Aug X) n × Y→ℂ) (v w : State) (q : M.PolarInput X Y n) :=
  (M.placed (y q.2.1)).kernelAt l N v w q.1 * F (M.live q)
theorem twisted_m (hy : Measurable y) {F : M.Base (Aug X) n × Y→ℂ} (m : Measurable F) (v w : State) :
    Measurable (M.twisted l N y F v w) :=
  (M.varying_kernel l N (q:=fun q : M.PolarInput X Y n=>q.1) measurable_fst (hy.comp measurable_snd.fst) v w).mul (m.comp M.live_m)

theorem twisted_cost {F : M.Base (Aug X) n × Y→ℂ} (h : M.Diagram a b ν F)
    (u : exactList a) (z : exactList b) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State,
      (∫⁻ q,‖M.twisted l N y F v w q‖ₑ ∂M.polarLaw n μ ν)≤ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  obtain ⟨P,r⟩:=M.paired_cost h u z
  obtain ⟨C,_,c⟩:=M.uniform_kernelAt_bound l N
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
      simp only [twisted,enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top,toll,←mul_assoc]
      exact mul_le_mul' (c (y x) v w q hq) (r _ hq (q.2,x))
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ (measure_ne_top μ univ)]
      refine (mul_le_mul' (d v w) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ),← ENNReal.ofReal_mul (by positivity)]
      unfold Measure.real
      congr 1
      ring

theorem rotor_graph (hy : Measurable y) [SFinite ν] {F : M.Base (Aug X) n × Y→ℂ} (h : M.Graph (Aug X) n a b ν F)
    (u : exactList a) (z : exactList b) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State,
      Integrable (M.twisted l N y F v w) (M.polarLaw n μ ν) ∧
      (∫ q,‖M.twisted l N y F v w q‖ ∂M.polarLaw n μ ν)≤‖v‖*(D*‖w‖) := by
  have j:=M.graph_rule h
  obtain ⟨D,e,b⟩:=M.twisted_cost l N y j u z μ
  refine ⟨D,e,fun v w=>?_⟩
  have i : Integrable (M.twisted l N y F v w) (M.polarLaw n μ ν) :=
    ⟨(M.twisted_m l N y hy j.1 v w).aestronglyMeasurable,(b v w).trans_lt ENNReal.ofReal_lt_top⟩
  have q:=b v w
  rw [←ofReal_integral_norm_eq_lintegral_enorm i,ENNReal.ofReal_le_ofReal_iff (by positivity)] at q
  exact ⟨i,q⟩

end Model

end UV.OpticalMoment
