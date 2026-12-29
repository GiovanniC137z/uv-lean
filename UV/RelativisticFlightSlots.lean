import UV.RelativisticFlightProduct
import UV.RelativisticFlightSign

/-! The active slots change with the counts. Deterministic finite rectangles stabilize pointwise, including for phases that depend on the entire stream. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {A E:Type}
open Finset

def mark (j:Slot) (w:Stream A):A:=(w j.1).1 j.2
def live (j:Slot) (w:Stream A):Prop:=j.2<(w j.1).2
def select [Zero E] (v:Slot→Stream A→E) (j:Slot) (w:Stream A):E:=
  if live j w then v j w else 0
def segment [AddCommMonoid E] (v:Slot→Stream A→E) (s:ℕ) (w:Stream A):E:=
  ∑ i∈range (w s).2,v (s,i) w
def batch [AddCommMonoid E] (v:Slot→Stream A→E) (D:Finset ℕ) (w:Stream A):E:=
  ∑ s∈D,segment v s w
def packet [AddCommMonoid E] [TopologicalSpace E] (v:Slot→Stream A→E) (w:Stream A):E:=
  ∑' s,segment v s w

theorem stabilized [AddCommMonoid E] (v:Slot→Stream A→E) (D:Finset ℕ) (w:Stream A):
    ∀ᶠ n in atTop,(∑ j∈D ×ˢ range n,select v j w)=batch v D w:=by
  filter_upwards [eventually_ge_atTop (D.sup fun s=>(w s).2)] with n hn
  rw [sum_product,batch]
  refine sum_congr rfl fun s hs=>?_
  have h:(w s).2≤n:=(le_sup (f:=fun s=>(w s).2) hs).trans hn
  unfold segment
  rw [←sum_subset (s₁:=range (w s).2) (s₂:=range n) (f:=fun i=>select v (s,i) w)
    (range_mono h) (fun i _ hi=>if_neg fun p=>hi (mem_range.mpr p))]
  exact sum_congr rfl fun i hi=>if_pos (mem_range.mp hi)

variable [MeasurableSpace A] [MeasurableSpace E]
theorem mark_m (i:Slot):Measurable (mark (A:=A) i):=
  (measurable_pi_apply _).comp (measurable_pi_apply i.1).fst

theorem live_m (i:Slot):MeasurableSet {w:Stream A|live i w}:=
  measurableSet_lt measurable_const (measurable_pi_apply i.1).snd

theorem select_m [Zero E] {v:Slot→Stream A→E} (m:∀ i,Measurable (v i)) (i:Slot):
    Measurable (select v i):=Measurable.ite (live_m i) (m i) measurable_const

theorem segment_m [AddCommMonoid E] [MeasurableAdd₂ E] {v:Slot→Stream A→E}
    (m:∀ i,Measurable (v i)) (s:ℕ):Measurable (segment v s):=by
  have e:Measurable (fun w:Stream A=> ((fun i=>v (s,i) w),(w s).2)):=
    Measurable.prodMk (measurable_pi_lambda _ fun i=>m _) (measurable_pi_apply s).snd
  exact (Config.total_m (g:=id) measurable_id).comp e

omit [MeasurableSpace A] [MeasurableSpace E] in
theorem select_odd [AddCommGroup E] {v:Slot→Stream A→E} {f:A→A} (h:OddAt (swapAt f) v):
    OddAt (swapAt f) (select v):=by
  intro i j w
  simp only [select, show live j (swapAt f i w)=live j w from rfl,h i j w]
  split_ifs <;> simp


end UV.Flight
