import UV.MagneticConversionClusterIndependent
import Mathlib.Analysis.Calculus.MeanValue

/-! Finite moment-cumulant recursion. The distinguished element is used only to choose the component to remove. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {I:Type} [LinearOrder I]

abbrev Table (I:Type):=Finset I→ℂ

def blocks (s:Finset I) (r:I):Finset (Finset I):=s.powerset.filter (r∈·)

@[simp] theorem mem_blocks {s t:Finset I} {r:I}:t∈blocks s r ↔ t⊆s ∧ r∈t:=by
  simp [blocks]

theorem smaller {s t:Finset I} {r:I} (h:t∈(blocks s r).erase s):t⊂s:=by
  obtain ⟨ne,a⟩:=Finset.mem_erase.mp h
  exact Finset.ssubset_iff_subset_ne.mpr ⟨(mem_blocks.mp a).1,ne⟩

def connected (M:Table I) (s:Finset I):ℂ:=
  if h:s.Nonempty then M s - ∑ t∈((blocks s (s.min' h)).erase s).attach,
    connected M t.val*M (s\t.val)
  else 0
termination_by s.card
decreasing_by exact Finset.card_lt_card (smaller t.prop)

theorem cumulant (M:Table I) {s:Finset I} (h:s.Nonempty):
    connected M s=M s-∑ t∈(blocks s (s.min' h)).erase s,connected M t*M (s\t):=by
  rw [connected,dif_pos h,Finset.sum_attach _ (fun t=>connected M t*M (s\t))]

theorem recover (M:Table I) (e:M ∅=1) {s:Finset I} (h:s.Nonempty):
    ∑ t∈blocks s (s.min' h),connected M t*M (s\t)=M s:=by
  have a:s∈blocks s (s.min' h):=mem_blocks.mpr ⟨Finset.Subset.refl _,Finset.min'_mem _ _⟩
  rw [←Finset.add_sum_erase _ _ a,Finset.sdiff_self,e,mul_one,cumulant M h,sub_add_cancel]


end Cluster
end UV.Conversion
