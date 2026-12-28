import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The carrier-time white noise has a complete orthonormal system with continuous representatives. This makes each projected Coulomb potential a genuine continuous input of the slab determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open TopologicalSpace InnerProductSpace
abbrev Signal := Lp ℝ 2 (volume : Measure ℝ)

def regular : Submodule ℝ Signal where
  carrier := {h | ∃ f : ℝ → ℝ, Continuous f ∧ f =ᵐ[volume] h}
  zero_mem' := ⟨0,continuous_zero,(Lp.coeFn_zero ℝ 2 volume).symm⟩
  add_mem' := by
    rintro x y ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f+g,hf.add hg,?_⟩
    exact (ef.add eg).trans (Lp.coeFn_add x y).symm
  smul_mem' := by
    rintro c x ⟨f,hf,ef⟩
    refine ⟨fun t => c*f t,continuous_const.mul hf,?_⟩
    filter_upwards [Lp.coeFn_smul c x,ef] with t h ht
    simp [h,ht]

theorem regular_dense : Dense (regular:Set Signal) := by
  apply (Lp.boundedContinuousFunction_dense ℝ (volume : Measure ℝ)
    (p:=2) (by norm_num)).mono
  intro x hx
  obtain ⟨f,hf⟩ := Lp.mem_boundedContinuousFunction_iff.mp hx
  have h := (f.toContinuousMap.coeFn_toAEEqFun volume).symm
  rw [hf] at h
  exact ⟨f,f.continuous,h⟩

open scoped ENNReal
local instance : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

local instance : SecondCountableTopology Signal :=
  Lp.SecondCountableTopology (p:=2) (E:=ℝ) (μ:=(volume:Measure ℝ))
local instance : SeparableSpace regular := by
  change SeparableSpace {x : Signal // x∈regular}
  exact @SecondCountableTopology.to_separableSpace _ _
    (TopologicalSpace.Subtype.secondCountableTopology (regular:Set Signal))

def seq (j : ℕ) : Signal := (denseSeq regular j).val
theorem seq_dense : DenseRange seq := by
  have h : DenseRange (fun x : regular => (x.val : Signal)) := by
    exact regular_dense.mono (by intro x hx; exact ⟨⟨x,hx⟩,rfl⟩)
  exact h.comp (denseRange_denseSeq _) continuous_subtype_val

def steps := gramSchmidtNormed ℝ seq
abbrev Tone := {j : ℕ // steps j≠0}

theorem step_span : Submodule.span ℝ (range steps) = Submodule.span ℝ (range seq) :=
  (span_gramSchmidtNormed_range (𝕜:=ℝ) seq).trans (span_gramSchmidt ℝ seq)

theorem steps_regular (j : ℕ) : steps j ∈ regular := by
  have h : Submodule.span ℝ (range steps) ≤ regular := by
    rw [step_span]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (denseSeq regular i).property)
  exact h (Submodule.subset_span (mem_range_self j))

def tone (j : Tone) := steps j.val
theorem tone_orthogonal : Orthonormal ℝ tone :=
  gramSchmidtNormed_orthonormal' (𝕜:=ℝ) seq

theorem tone_complete :
    ⊤ ≤ (Submodule.span ℝ (range tone)).topologicalClosure := by
  have h : Submodule.span ℝ (range seq) ≤ Submodule.span ℝ (range tone) := by
    rw [← step_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    by_cases hj : steps j=0
    · rw [hj]; exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  intro x _
  exact closure_mono (show range seq ⊆ (Submodule.span ℝ (range tone) : Set Signal) from
    fun _ hx => h (Submodule.subset_span hx)) (seq_dense x)

def clockBasis : HilbertBasis Tone ℝ Signal :=
  HilbertBasis.mk tone_orthogonal tone_complete

theorem regular_basis (j : Tone) : clockBasis j ∈ regular := by
  rw [clockBasis,HilbertBasis.coe_mk]
  exact steps_regular j.val

def sound (j : Tone) : ℝ → ℝ := (regular_basis j).choose
theorem sound_cont (j : Tone) : Continuous (sound j) := (regular_basis j).choose_spec.1
theorem sound_ae (j : Tone) : sound j =ᵐ[volume] clockBasis j := (regular_basis j).choose_spec.2

end UV.SlabPhoton.Vacuum
