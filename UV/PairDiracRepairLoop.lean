import UV.PairDiracRepairReading
import UV.PairDiracRepairClosed

/-! A closed physical word at any field order. Its majorant depends only on the marks, and is uniform in every photon variable and all chord fractions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] (p : Parameters) (n : ℕ) (D : ℕ → Reading X)

def loopValue (x : X) := traceIntegrand p.model n (fun i => (D i).segment p) x

def loopPrice (x : X) := ∏ i ∈ Finset.range (n+2),(D i).event.price p.a x

theorem physical_loop {r : ℕ} (hr : r<n+2) (hh : (D r).event.hop) :
    Estimate (traceLaw n) (loopValue p n D) (loopPrice p n D) := by
  let C := (4*π*p.T)^(n+2)
  have ht := p.ht
  have hc : 0≤C := by unfold C; positivity
  refine ⟨trace_meas p.model n (fun i => (D i).segment p),
    fun x => Finset.prod_nonneg (fun i _ => (D i).event.price_nonneg p.a x),
    C*(∏ i ∈ Finset.range (n+2),(D i).budget p),
    mul_nonneg hc (Finset.prod_nonneg fun i _ => ((D i).specification p).2.1),fun x => ?_⟩
  have hu := closed_cycle p.model p.ht.le n (fun i => (D i).segment p)
    (fun i => (D i).charge p) (fun i _ => ((D i).specification p).2.2.1) hr
    (((D r).specification p).2.2.2 hh) x
  simp only [Reading.charge,Finset.prod_mul_distrib] at hu
  rw [mul_assoc]
  exact hu

end UV.FixedShell
