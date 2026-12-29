import UV.HeatBulkExpense

/-! Collect a single table of background envelopes, simultaneously valid for all entries and radial parameters. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open Matrix FiniteHop
variable {I:Type}


variable {P:Table I} {A:ArrayField Ω I} {U:Ω→Table I}

def Estimates (c:ℝ) (P U:Table I) (A:Sign→Mat I):Prop:=
  ∀ i j,Bound (P i j) (c*U i j) (fun s=>A s i j)

theorem Stable.collect [Fintype I] (h:Stable μ c P A):
    ∃ U,Incurs μ P U ∧ ∀ᵐ x ∂μ,∀ t,Estimates c P (U x) (A x t):=by
  choose r a b d e m using fun i j=>(h i j).2
  let F:=fun x:Ω=>Matrix.of (fun i j=>r i j x)
  refine ⟨F,fun i j=>⟨a i j,b i j,d i j,e i j⟩,?_⟩
  filter_upwards [ae_all_iff.mpr (fun i=>ae_all_iff.mpr (m i))] with x z
  exact fun t i j=>z i j t

theorem Incurs.stable (h:Incurs μ P U)
    (f:∀ᵐ x ∂μ,∀ t,Estimates c P (U x) (A x t)):Stable μ c P A:=by
  intro i j
  obtain ⟨a,b,d,e⟩:=h i j
  exact ⟨h.base i j,_,a,b,d,e,f.mono fun _ z t=>z t i j⟩

theorem Incurs.grow {Q:Table I} (h:Incurs μ P U) (f:∀ i j,P i j≤Q i j):Incurs μ Q U:=by
  intro i j
  obtain ⟨a,b,d,e⟩:=h i j
  exact ⟨a,b,d,e.trans (f ..)⟩

end Fluctuation
end UV.HeatBulk
