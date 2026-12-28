import UV.PairDiracRepairLattice

/-! The product measure keeps the charged trace lattice index and all real carrier variables. The right side contains only the remaining photon and straight-chord costs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 3500000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {T : ℝ} (M : Model)

theorem closed_cycle (ht : 0≤T) (n : ℕ) (D : ℕ → Segment X T)
    (b : ℕ → X → ℝ) (h : ∀ i < n+2, BoundedSite (D i).source (b i))
    {r : ℕ} (hr : r < n+2) (hs : SummedSite (D r).source (b r)) (x : X) :
    Absolute (traceLaw n) (traceIntegrand M n D x)
      ((4*π*T)^(n+2) * ∏ i ∈ Finset.range (n+2),b i x) := by
  unfold traceIntegrand
  obtain ⟨hi,hu⟩ := one_summed (Finset.mem_range.mpr hr)
    (fun i => (D i).source.mass x) (fun i => b i x)
    (fun i _ => (D i).source.nonneg x)
    (fun i hi => h i (Finset.mem_range.mp hi) x) (hs x)
  have hm := (trace_meas M n D).comp
    ((show Measurable (fun _ : TraceSpace n => x) from measurable_const).prodMk measurable_id)
  simp only [Function.comp_def,id_eq,traceIntegrand] at hm
  refine (absolute_lattice hm (hi.mul_left ((4*π*T)^(n+2))) (fun j => ?_)).weaken ?_
  · change Absolute volume (loopPort T n (track M D x j)) _
    have hc : Absolute volume (loopPort T n (track M D x j))
        (loopCost T n (track M D x j)) := cycle_estimate ht n (track M D x j)
    rw [track_prod] at hc
    exact hc
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem trace_value (ht : 0<T) (n : ℕ) (D : ℕ → Segment X T)
    (x : X) (j : Site) :
    (∫ z, traceIntegrand M n D x (j,z)) = ((2*π:ℝ):ℂ)^(n+2) *
      diag T (sewAll T (n+1) (track M D x j)) := by
  unfold traceIntegrand
  exact carrier_closed ht n (track M D x j)

end UV.FixedShell
