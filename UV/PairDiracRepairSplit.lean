import UV.PairDiracRepairDiagrams
import UV.PairDiracRepairBridge

/-! Split the difference at the distinguished position of a cyclic word. The auxiliary hop has no photon end. Each term after this exact split is an instance of the same diagram theorem. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] (p : Parameters)

def splice (d : Reading X) (k : Slot) (tail : ℕ → Reading X) : ℕ → Reading X
  | 0 => ⟨.unmarked d.translation,false,false,d.translation,d.left,k⟩
  | 1 => {d with active := true, pre := false, left := k}
  | n+2 => tail n

def supplied (d : Reading X) (x : X) (j : Site) := atSite p.model (j+d.translation.move x)
def slotEdge (d : Reading X) (x : X) (j : Site) := chargedEdge p.model (d.segment p) x j

theorem splice_entry (d : Reading X) (tail : ℕ → Reading X)
    (x : X) (j : Site) {t s : ℝ} (ht : t∈Icc 0 p.T) (hs : s∈Icc 0 p.T) :
    let r := supplied p d x j
    ((before r p.T t s - before (empty r) p.T t s) * d.event.value p.model p.a x j s)
        d.left d.right =
      -(∫ u, ∑ k : Slot, (slotEdge p (splice d k tail 0) x j).val t u *
        (slotEdge p (splice d k tail 1) x j).val u s ∂spanTime p.T) := by
  intro r
  refine (difference_entry r ht hs _ _ _).trans ?_
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=p.T))] with u hu
  have h := Ioc_subset_Icc_self hu
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold slotEdge
  rw [Reading.entry _ _ _ _ h ht,Reading.entry _ _ _ _ hs h]
  rfl

theorem split_loop (n : ℕ) (d : Reading X) (k : Slot) (tail : ℕ → Reading X) :
    Diagram p (traceLaw n) (loopValue p n (splice d k tail))
      (loopEnds n (splice d k tail)) :=
  .loop n (splice d k tail) (r:=0) (by omega) (by exact True.intro)

def marked {m : ℕ} (b : Route X) (l : Chord X m) (d : Reading X)
    (tail : ℕ → Reading X) : ℕ → Reading X
  | 0 => {d with event := .pair b l, active := false, pre := true}
  | n+1 => tail n

theorem marked_loop {m : ℕ} (n : ℕ) (b : Route X) (l : Chord X m)
    (d : Reading X) (tail : ℕ → Reading X) :
    Diagram p (traceLaw n) (loopValue p n (marked b l d tail))
      (loopEnds n (marked b l d tail)) :=
  .loop n (marked b l d tail) (r:=0) (by omega) (by exact True.intro)

theorem cycle_pivot {I : Type} [Fintype I] (b w a : Sq I) :
    (b*w*a).trace=(w*(a*b)).trace := by
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]

end UV.FixedShell
