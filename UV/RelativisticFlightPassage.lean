import UV.RelativisticFlightSlots

/-! Two applications of Fatou. First exhaust the occupied slots, then exhaust the shells in the Lévy measure. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
open Finset

variable {W E:Type} [MeasurableSpace W] {P:Measure W}

theorem limit_bound {g:ℕ→W→ℝ≥0∞} {G:W→ℝ≥0∞} {C:ℝ≥0∞}
    (m:∀ n,Measurable (g n)) (h:∀ᵐ w ∂P,Tendsto (fun n=>g n w) atTop (𝓝 (G w)))
    (b:∀ n,(∫⁻ w,g n w ∂P)≤C):
    (∫⁻ w,G w ∂P)≤C:=by
  calc
    _ = ∫⁻ w,liminf (fun n=>g n w) atTop ∂P:=lintegral_congr_ae
      (h.mono (fun _ t=>t.liminf_eq.symm))
    _ ≤ _ :=lintegral_liminf_le m
    _ ≤ liminf (fun _:ℕ=>C) atTop :=liminf_le_liminf (.of_forall b)
    _ = C:=liminf_const _

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {A:Type} [MeasurableSpace A] {μ:Measure (Stream A)} {v:Slot→Stream A→E}
variable {C:ℝ≥0∞} {F:E→ℝ≥0∞}

theorem slots_bound (D:Finset ℕ) (m:∀ i,Measurable (v i)) (a:Measurable F)
    (b:∀ n,(∫⁻ w,F (∑ j∈D ×ˢ Finset.range n,select v j w) ∂μ)≤C):
    (∫⁻ w,F (batch v D w) ∂μ)≤C:=by
  refine limit_bound (g:=fun n w=>F (∑ j∈D ×ˢ Finset.range n,select v j w)) ?_ ?_ b
  · exact fun n=>a.comp (Finset.measurable_sum _ fun j _=>select_m m j)
  exact .of_forall fun w=>tendsto_const_nhds.congr' ((stabilized v D w).mono
    fun _ e=>congrArg F e.symm)

theorem packet_bound (m:∀ i,Measurable (v i)) (a:Continuous F)
    (h:∀ᵐ w ∂μ,Summable fun s=>segment v s w)
    (b:∀ D,(∫⁻ w,F (batch v D w) ∂μ)≤C):
    (∫⁻ w,F (packet v w) ∂μ)≤C:=by
  refine limit_bound (g:=fun n w=>F (batch v (Finset.range n) w)) ?_ ?_ (fun n=>b (Finset.range n))
  · exact fun n=>a.measurable.comp (Finset.measurable_sum _ fun s _=>segment_m m s)
  exact h.mono fun _ t=>a.continuousAt.tendsto.comp t.hasSum.tendsto_sum_nat


end UV.Flight
