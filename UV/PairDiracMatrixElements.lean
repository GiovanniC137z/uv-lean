import UV.PairDiracFiber
import Mathlib.MeasureTheory.Integral.Pi

/-! Any fixed spin contraction is allowed, in particular the
closed trace or a selected open matrix element. Separate charged
variables are retained in the finite product. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X Ω : Type} [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Ω]
    {ν : Measure Ω} {F : X → Ω → Spin}

def Bound (ν : Measure Ω) (H : X → Ω → ℂ) :=
  Measurable (Function.uncurry H) ∧
    ∃ C : ℝ,0≤C ∧ ∀ x,Integrable (H x) ν ∧ (∫ y,‖H x y‖ ∂ν)≤C

def Limit (ν : Measure Ω) (H : X → Ω → ℂ) :=
  Continuous (fun x => ∫ y,H x y ∂ν)

def trace : Spin →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.trace
    map_add' := fun A B => Matrix.trace_add A B
    map_smul' := fun a A => Matrix.trace_smul a A }

def entry (i j : Fin 4) : Spin →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A i j
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

omit [TopologicalSpace X] in
theorem element_cost (P : Spin →L[ℂ] ℂ) (hm : Measurable (Function.uncurry F))
    (hb : ∃ C : ℝ,0≤C ∧ ∀ x,Integrable (F x) ν ∧ (∫ y,‖F x y‖ ∂ν)≤C) :
    Bound ν (fun x y => P (F x y)) := by
  obtain ⟨C,hc,ha⟩ := hb
  refine ⟨P.continuous.measurable.comp hm,‖P‖*C,by positivity,fun x => ?_⟩
  have hi := P.integrable_comp (ha x).1
  refine ⟨hi,?_⟩
  exact (integral_mono hi.norm ((ha x).1.norm.const_mul ‖P‖)
    (fun y => P.le_opNorm (F x y))).trans ((integral_const_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (ha x).2 (norm_nonneg _)))

theorem element_uniform (P : Spin →L[ℂ] ℂ) (h : Uniform ν F) :
    Bound ν (fun x y => P (F x y)) ∧ Limit ν (fun x y => P (F x y)) := by
  refine ⟨element_cost P h.1 h.2.1,?_⟩
  unfold Limit
  simp_rw [P.integral_comp_comm (fiber_int h _)]
  exact P.continuous.comp h.2.2

omit [TopologicalSpace X] in
theorem bound_pull {T : Type} [MeasurableSpace T] {H : X → Ω → ℂ}
    (h : Bound ν H) {g : T → X} (hg : Measurable g) : Bound ν (fun x => H (g x)) := by
  obtain ⟨hm,C,hc,ha⟩ := h
  exact ⟨hm.comp ((hg.comp measurable_fst).prodMk measurable_snd),
    C,hc,fun x => ha (g x)⟩

end UV.PairPlane.Diagonal
