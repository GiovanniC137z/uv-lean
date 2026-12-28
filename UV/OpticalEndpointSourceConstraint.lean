import UV.OpticalEndpointSourceApplication

/-! All observations of the constrained normal connection are read from one boundary field. The graph pushforward is proved for any boundary law, including coupled vector, scalar and gauge entries. -/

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
open CircleClock RadialCut
abbrev BoundaryData (I : Type) := I→Site→ℂ
abbrev ExtensionData (I : Type) := ℝ→BoundaryData I
variable {I : Type}

def extendData (A : BoundaryData I) (y : ℝ) (i : I) (k : Site) :=
  constitutiveExtension ‖M.momentum k‖ (A i k) y
theorem extend_m : Measurable (M.extendData (I:=I)) :=
  measurable_pi_lambda _ fun _=>measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun k=>
    measurable_const.mul ((measurable_pi_apply k).comp (measurable_pi_apply i))

theorem trace_field (A : BoundaryData I) : M.extendData A 0=A :=
  funext fun _=>funext fun _=>constitutiveExtension_trace ..
theorem sew_field (A : BoundaryData I) (s t : ℝ) :
    M.extendData (M.extendData A s) t=M.extendData A (s+t) := by
  funext i k
  simp only [extendData,constitutiveExtension,←mul_assoc,←Complex.ofReal_mul,←exp_add]
  ring_nf

def jointGraph (μ : Measure (BoundaryData I)) :=
  μ.map (fun A=>(A,M.extendData A))
theorem joint_expectation (μ : Measure (BoundaryData I)) {H : BoundaryData I × ExtensionData I→ℂ}
    (h : Measurable H) :
    (∫ x,H x ∂M.jointGraph μ)=∫ A,H (A,M.extendData A) ∂μ :=
  integral_map (measurable_id.prodMk M.extend_m).aemeasurable h.aestronglyMeasurable

theorem constrained_sample (μ : Measure (BoundaryData I)) (p : M.Path) (t : ℝ) (i : I) (k : Site) :
    ∀ᵐ z ∂M.jointGraph μ,z.2 (M.aperture p t) i k=
          (exp (-(M.aperture p t*‖M.momentum k‖)):ℂ)*z.1 i k := by
  have h : MeasurableSet {z : BoundaryData I × ExtensionData I |
      z.2 (M.aperture p t) i k=(exp (-(M.aperture p t*‖M.momentum k‖)):ℂ)*z.1 i k} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  apply (ae_map_iff (μ:=μ) (f:=fun A=>(A,M.extendData A))
    (measurable_id.prodMk M.extend_m).aemeasurable h).mpr
  filter_upwards with A
  simp only [extendData,constitutiveExtension,neg_mul,mul_comm ‖M.momentum k‖]

end Model

end UV.OpticalMoment
