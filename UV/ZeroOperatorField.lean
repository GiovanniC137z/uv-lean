import UV.ZeroSectionMeas
import Mathlib.Analysis.Normed.Ring.Units

/-! Strong operator-norm measurability from coordinates of a
summable system of columns. Every sample has its own summable
majorant. The argument never assumes separability of the full
space of bounded operators. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.ExpandedFredholm UV.HeatLinkMaxwell

variable {H I Ω : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace Ω] [Countable I]

theorem measurable_sum {E : Type} [NormedAddCommGroup E]
    {g : Ω → E} (f : I → Ω → E) (h : ∀ i, StronglyMeasurable (f i))
    (hs : ∀ y, HasSum (fun i => f i y) (g y)) : StronglyMeasurable g := by
  refine stronglyMeasurable_of_tendsto
    (f:=fun s : Finset I => fun y => ∑ i ∈ s, f i y) atTop ?_ ?_
  · exact fun s => Finset.stronglyMeasurable_fun_sum s (fun i _ => h i)
  · exact tendsto_pi_nhds.mpr hs

theorem measurable_vector (b : HilbertBasis I ℂ H) (v : Ω → H)
    (h : ∀ i, Measurable (fun y => ⟪b i,v y⟫)) : StronglyMeasurable v := by
  apply measurable_sum (fun i y => ⟪b i,v y⟫ • b i)
  · exact fun i => (h i).stronglyMeasurable.smul stronglyMeasurable_const
  · exact fun y => by simpa only [HilbertBasis.repr_apply_apply] using b.hasSum_repr (v y)

variable [CompleteSpace H]

theorem measurable_nuclear (b : HilbertBasis I ℂ H) (A : Ω → H →L[ℂ] H)
    (h : ∀ i j, Measurable (fun y => ⟪b i,A y (b j)⟫))
    (hs : ∀ y, Summable (fun j => ‖A y (b j)‖)) : StronglyMeasurable A := by
  apply measurable_sum (fun j y => nuclearRankOne (b j) (A y (b j)))
  · intro j
    have hv := measurable_vector b (fun y => A y (b j)) (fun i => h i j)
    exact (ContinuousLinearMap.smulRightL ℂ H H (innerSL ℂ (b j))).continuous.comp_stronglyMeasurable hv
  · intro y
    obtain ⟨h₁,h₂⟩ := nuclear_columns b (A y) (hs y)
    exact (nuclear_operator_summable b (fun i => A y (b i)) h₁).hasSum_iff.mpr h₂

theorem measurable_inversion (A : Ω → H →L[ℂ] H) (h : StronglyMeasurable A)
    (hu : ∀ y, IsUnit (A y)) :
    StronglyMeasurable (fun y => Ring.inverse (A y)) := by
  refine ⟨fun n => SimpleFunc.map Ring.inverse (h.approx n),fun y => ?_⟩
  have hc : ContinuousAt Ring.inverse (A y) := by
    obtain ⟨a,ha⟩ := hu y
    rw [←ha]
    exact NormedRing.inverse_continuousAt a
  exact hc.tendsto.comp (h.tendsto_approx y)

end UV.RelativeSpectrum