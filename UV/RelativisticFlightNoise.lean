import UV.RelativisticFlightCurrent

/-! Variance estimate on measurable random phases, before any passage to a cut approximation. The outer counting measure retains every occupied bin, not just deterministic times. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

open Finset
variable {m T:ℝ}
abbrev rows (m T:ℝ):Measure (ℕ × Track):=Measure.count.prod (law m T)

def active (v:Slot→Track→ℂ) (x:ℕ × Track):=
  ∑ i∈range (x.2 x.1).2,ENNReal.ofReal (‖v (x.1,i) x.2‖^2)

theorem active_m {v:Slot→Track→ℂ} (a:∀ j,Measurable (v j)):Measurable (active v):=by
  apply measurable_from_prod_countable_right
  intro s
  exact segment_m (v:=fun j w=>ENNReal.ofReal (‖v j w‖^2))
    (fun j=>((a j).norm.pow_const _).ennreal_ofReal) s

theorem active_dom (D:Finset ℕ) (n:ℕ) (v:Slot→Track→ℂ) (w:Track):
    (∑ j∈D ×ˢ range n,ENNReal.ofReal (‖select v j w‖^2))≤
    ∑ s∈D,active v (s,w):=by
  rw [sum_product]
  refine sum_le_sum fun s _=>?_
  let B:=Finset.range n ∩ Finset.range (w s).2
  rw [←sum_subset (s₁:=B) (s₂:=Finset.range n)
    (f:=fun i=>ENNReal.ofReal (‖select v (s,i) w‖^2)) inter_subset_left (by
      intro i hi hi'
      have a:¬live (s,i) w:=fun l=>hi' (mem_inter.mpr ⟨hi,mem_range.mpr l⟩)
      simp [select,a])]
  unfold active
  refine le_trans ?_ (sum_le_sum_of_subset (s:=B) (t:=Finset.range (w s).2) inter_subset_right)
  exact sum_le_sum fun i hi=>by
    rw [select,if_pos (show live (s,i) w from mem_range.mp (mem_inter.mp hi).2)]

theorem active_estimate {v:Slot→Track→ℂ} {p:S}
    (a:∀ j,Measurable (v j)) (o:OddAt (change p) v)
    (h:∀ᵐ w ∂law m T,Summable fun s=>segment v s w):
    (∫⁻ w,ENNReal.ofReal (‖packet v w‖^2) ∂law m T)≤∫⁻ x,active v x ∂rows m T:=by
  have b:=active_m a
  rw [rows,lintegral_prod_symm _ b.aemeasurable]
  simp_rw [lintegral_count]
  refine packet_bound (F:=fun z:ℂ=>ENNReal.ofReal (‖z‖^2)) a (ENNReal.continuous_ofReal.comp (continuous_norm.pow _)) h fun D=>?_
  refine slots_bound _ a (F:=fun z:ℂ=>ENNReal.ofReal (‖z‖^2)) (by fun_prop) fun n=>?_
  rw [signed_variance (swapAt_mp _ (reflect_mp m T p) (reflect_zero p))
    (select_m a) (select_odd o)]
  exact lintegral_mono fun w=>(active_dom D n v w).trans (ENNReal.sum_le_tsum _)


end UV.Flight
