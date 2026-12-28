import UV.PairDiracRepairReading

/-! Open physical words, without any condition on how many pair insertions occur. This includes the zeroth order line with no interior vertices. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ} (p : Parameters)
    (D : Fin n → Reading X) (s : Times Y n) (f g : Packet X)

def pathValue (x : X) := runOpen p.model (fun i => (D i).segment p) s f g x

def pathPrice (x : X) := ∏ i,(D i).event.price p.a x

theorem physical_path (ν : Measure Y) [IsFiniteMeasure ν] :
    Estimate (Measure.count.prod ν) (pathValue p D s f g) (pathPrice p D) := by
  refine ⟨run_meas p.model (fun i => (D i).segment p) s f g,
    fun x => Finset.prod_nonneg (fun i _ => (D i).event.price_nonneg p.a x),
    ν.real univ*(f.test.cost+g.test.cost)*(∏ i,2*(D i).budget p),
    mul_nonneg (mul_nonneg measureReal_nonneg (add_nonneg f.test.nonneg g.test.nonneg))
      (Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num)
        ((D i).specification p).2.1),fun x => ?_⟩
  have hu := run_bound p.model (fun i => (D i).segment p) s f g (fun i => (D i).charge p)
    (fun i => ((D i).specification p).2.2.1) ν x
  have he (i : Fin n) : 2*(D i).charge p x =
      (2*(D i).budget p)*(D i).event.price p.a x := (mul_assoc _ _ _).symm
  simp only [he] at hu
  rw [Finset.prod_mul_distrib] at hu
  rw [mul_assoc]
  exact hu

end UV.FixedShell
