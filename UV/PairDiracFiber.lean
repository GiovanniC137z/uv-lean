import UV.PairDiracUniform
import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute estimates before any integrations, together with
continuity after the charged variables have been integrated.
Uniform refers to the full norm integral over all of these variables. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
scoped instance spinMeasurable : MeasurableSpace Spin := borel Spin
scoped instance spinBorel : BorelSpace Spin := ⟨rfl⟩

variable {X Ω : Type} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
    {ν : Measure Ω} {F G : X → Ω → Spin}

def Uniform (ν : Measure Ω) (F : X → Ω → Spin) : Prop :=
  Measurable (Function.uncurry F) ∧
    (∃ C : ℝ,0≤C ∧ ∀ x,Integrable (F x) ν ∧ (∫ y,‖F x y‖ ∂ν) ≤ C) ∧
    Continuous (fun x => ∫ y,F x y ∂ν)

theorem fiber_int (h : Uniform ν F) (x : X) : Integrable (F x) ν := by
  obtain ⟨_,_,b⟩ := h.2.1
  exact (b x).1

theorem fiber_sub (hF : Uniform ν F) (hG : Uniform ν G) :
    Uniform ν (fun x y => F x y-G x y) := by
  obtain ⟨A,ha,fa⟩ := hF.2.1
  obtain ⟨B,hb,fb⟩ := hG.2.1
  refine ⟨hF.1.sub hG.1,⟨A+B,add_nonneg ha hb,fun x => ?_⟩,?_⟩
  · have hi := (fa x).1.sub (fb x).1
    refine ⟨hi,?_⟩
    apply (integral_mono hi.norm ((fa x).1.norm.add (fb x).1.norm)
      (fun y => norm_sub_le _ _)).trans
    simp only [Pi.add_apply]
    rw [integral_add (fa x).1.norm (fb x).1.norm]
    exact add_le_add (fa x).2 (fb x).2
  · have he (x) : (∫ y,F x y-G x y ∂ν)=(∫ y,F x y ∂ν)-(∫ y,G x y ∂ν) :=
      integral_sub (fa x).1 (fb x).1
    simp_rw [he]
    exact hF.2.2.sub hG.2.2

theorem fiber_pull {P : Type} [TopologicalSpace P] [MeasurableSpace P] {T : P → X}
    (h : Uniform ν F) (hm : Measurable T) (ht : Continuous T) :
    Uniform ν (fun p => F (T p)) := by
  obtain ⟨A,ha,hb⟩ := h.2.1
  exact ⟨h.1.comp ((hm.comp measurable_fst).prodMk measurable_snd),
    ⟨A,ha,fun p => hb (T p)⟩,h.2.2.comp ht⟩

theorem fiber_word [SecondCountableTopology X] [BorelSpace X]
    {H : Symbol X} (h : Word X 5 H) : Uniform volume H :=
  ⟨(smooth h).measurable,uniform_word h,word_cont h⟩

theorem fiber_const (h : Uniform ν F) (a : ℂ) :
    Uniform ν (fun x y => a • F x y) := by
  obtain ⟨A,ha,fa⟩ := h.2.1
  refine ⟨(show Measurable (fun _ : X × Ω => a) from measurable_const).smul h.1,⟨‖a‖*A,by positivity,fun x => ?_⟩,?_⟩
  · refine ⟨(fa x).1.smul a,?_⟩
    simp_rw [norm_smul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (fa x).2 (norm_nonneg _)
  · simp_rw [integral_smul]
    exact continuous_const.smul h.2.2

end UV.PairPlane.Diagonal
