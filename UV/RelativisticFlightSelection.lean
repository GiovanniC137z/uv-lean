import UV.RelativisticFlightSlots
import UV.RelativisticFlightCosh

/-! Comparison of active rectangular truncations with the total additive and multiplicative cost on every occupied slot. -/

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

variable {g:A→ℝ} {D:Finset ℕ} {n:ℕ}
variable [NormedAddCommGroup E]

theorem select_sum {v:Slot→Stream A→E} (h:∀ j w,‖v j w‖^2≤g (mark j w)) (w:Stream A):
    (∑ j∈D ×ˢ Finset.range n,ENNReal.ofReal (‖select v j w‖^2))≤
    ∑ s∈D,Config.total (fun a=>ENNReal.ofReal (g a)) (w s):=by
  rw [sum_product]
  refine sum_le_sum fun s _=>?_
  let B:=Finset.range n ∩ Finset.range (w s).2
  rw [←sum_subset (s₁:=B) (s₂:=Finset.range n)
    (f:=fun i=>ENNReal.ofReal (‖select v (s,i) w‖^2)) inter_subset_left (by
      intro i hi hi'
      have a:¬live (s,i) w:=fun l=>hi' (mem_inter.mpr ⟨hi,mem_range.mpr l⟩)
      simp [select,a])]
  unfold Config.total
  refine le_trans ?_ (sum_le_sum_of_subset (s:=B) (t:=Finset.range (w s).2) inter_subset_right)
  exact sum_le_sum fun i hi=>by
    rw [select,if_pos (show live (s,i) w from mem_range.mp (mem_inter.mp hi).2)]
    exact ENNReal.ofReal_le_ofReal (h (s,i) w)

theorem select_prod {v:Slot→Stream A→ℝ} (a:∀ j w,|v j w|≤1) (b:∀ x,0≤g x)
    (h:∀ j w,(v j w)^2≤g (mark j w)) (w:Stream A):
    ENNReal.ofReal (∏ j∈D ×ˢ Finset.range n,cosh (select v j w))≤
    ENNReal.ofReal (∏ s∈D,Config.tensor (fun x=>1+g x) (w s)):=by
  have p (w:Config A):0≤Config.tensor (fun x=>1+g x) w:=
    prod_nonneg fun i _=>add_nonneg zero_le_one (b _)
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _=>(cosh_pos _).le),
    ENNReal.ofReal_prod_of_nonneg (fun _ _=>p _),prod_product]
  refine prod_le_prod' fun s _=>?_
  let B:=Finset.range n ∩ Finset.range (w s).2
  rw [←prod_subset (s₁:=B) (s₂:=Finset.range n)
    (f:=fun i=>ENNReal.ofReal (cosh (select v (s,i) w))) inter_subset_left (by
      intro i hi hi'
      have z:¬live (s,i) w:=fun l=>hi' (mem_inter.mpr ⟨hi,mem_range.mpr l⟩)
      simp [select,z]),Config.tensor,ENNReal.ofReal_prod_of_nonneg
        (fun _ _=>add_nonneg zero_le_one (b _))]
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le' (s:=B) (t:=Finset.range (w s).2)
    inter_subset_right ?_)
  · exact prod_le_prod' fun i hi=>by
      rw [select,if_pos (show live (s,i) w from mem_range.mp (mem_inter.mp hi).2)]
      exact ENNReal.ofReal_le_ofReal ((cosh_small (a _ _)).trans (add_le_add_left (h (s,i) w) _))
  intro i _ _
  exact ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (b _)))


end UV.Flight
