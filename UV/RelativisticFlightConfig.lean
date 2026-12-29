import UV.RelativisticFlightHeat
import UV.NonnegativeCompoundPoisson
import Mathlib.Probability.ProductMeasure

/-! A finite Poisson configuration with labelled marks. The count field is exact, unused slots are zero, and the empty event has the prescribed mass. No separate normalization of the mark intensity is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {A:Type} [MeasurableSpace A] [Zero A] (μ:Measure A) [IsFiniteMeasure μ]

abbrev Config (A:Type) := (ℕ→A) × ℕ

def array (n:ℕ) (x:Fin n→A):Config A:=(fun i=>if h:i<n then x ⟨i,h⟩ else 0,n)
def block (n:ℕ):=Measure.pi (fun _:Fin n=>μ)
def weight (n:ℕ):=exp (-μ.real univ)/n.factorial
def cloud:Measure (Config A):=Measure.sum fun n=>ENNReal.ofReal (weight μ n) •
  (block μ n).map (array n)

omit [IsFiniteMeasure μ] [Zero A] in
theorem wp (n:ℕ):0≤weight μ n:=by unfold weight;positivity

theorem array_m (n:ℕ):Measurable (array (A:=A) n):=by
  refine Measurable.prodMk (measurable_pi_lambda _ fun i=>?_) measurable_const
  by_cases h:i<n
  · simp only [dif_pos h];exact measurable_pi_apply _
  simp only [dif_neg h];exact measurable_const

instance : IsProbabilityMeasure (cloud μ):=by
  constructor
  have e:μ univ=ENNReal.ofReal (μ.real univ):=(ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [cloud,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.map_apply (array_m _) MeasurableSet.univ,smul_eq_mul,
    preimage_univ,block,Measure.pi_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,e]
  have h:=compoundPoisson_exponential_series (μ.real univ) (μ.real univ)
  simp_rw [←ENNReal.ofReal_pow measureReal_nonneg,←ENNReal.ofReal_mul (wp μ _)]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg (wp μ n) (by positivity)) h.summable,
    ←show (fun n=>exp (-μ.real univ)/(n.factorial:ℝ)*μ.real univ^n)=(fun n=>weight μ n*μ.real univ^n) from rfl,h.tsum_eq]
  simp

namespace Config
variable {μ}
def total {E:Type} [AddCommMonoid E] (g:A→E) (w:Config A):=∑ i∈Finset.range w.2,g (w.1 i)
def tensor {E:Type} [CommMonoid E] (g:A→E) (w:Config A):=∏ i∈Finset.range w.2,g (w.1 i)

omit [Zero A] in
theorem total_m {E:Type} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {g:A→E} (h:Measurable g):Measurable (total g):=by
  apply measurable_from_prod_countable_left
  exact fun n=>Finset.measurable_sum (Finset.range n) fun i _=>h.comp (measurable_pi_apply _)

omit [Zero A] in
theorem tensor_m {E:Type} [CommMonoid E] [MeasurableSpace E] [MeasurableMul₂ E]
    {g:A→E} (h:Measurable g):Measurable (tensor g):=by
  apply measurable_from_prod_countable_left
  exact fun n=>Finset.measurable_prod (Finset.range n) fun i _=>h.comp (measurable_pi_apply _)

omit [MeasurableSpace A] in
theorem array_total {E:Type} [AddCommMonoid E] (g:A→E) (n:ℕ) (x:Fin n→A):
    total g (array n x)=∑ i,g (x i):=by
  rw [total,←Fin.sum_univ_eq_sum_range]
  simp [array]

omit [MeasurableSpace A] in
theorem array_tensor {E:Type} [CommMonoid E] (g:A→E) (n:ℕ) (x:Fin n→A):
    tensor g (array n x)=∏ i,g (x i):=by
  rw [tensor,←Fin.prod_univ_eq_prod_range]
  simp [array]

end Config


end UV.Flight
