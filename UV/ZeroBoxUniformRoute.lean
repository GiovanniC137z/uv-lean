import UV.ZeroBoxUniformAway

/-! Round only independent external transfers. Compute the injection, return transfer and entire internal flow from the same rounded data, retaining the four balance equations. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)
    (s : Sides) (i : ℕ) (p : G.Transfers)

def injectionAt : Fin n → V :=
  G.injection (sample (s.step i) ∘ p)

theorem insertion :
    injectionAt G s i p = s.snap i (G.injection p) := by
  funext j
  by_cases h : j ∈ G.marked
  · simp only [injectionAt, injection,dif_pos h,Sides.snap,Function.comp_apply]
  simp only [injectionAt,injection,dif_neg h,Sides.snap,Function.comp_apply,Sides.sample_zero]

theorem marked (j : ↥G.marked) :
    injectionAt G s i p j = sample (s.step i) (p j) := by
  simp [injectionAt,injection,j.property]

theorem injection_grid (j : Fin n) : Grid (s.step i) (point (injectionAt G s i p j)) := by
  rw [insertion]
  exact grid_sample _ _

def returnTransfer (q : Fin n → V) := - ∑ j, q j

theorem conserved :
    returnTransfer (injectionAt G s i p) + ∑ j,injectionAt G s i p j = 0 :=
  neg_add_cancel _

theorem return_grid : Grid (s.step i) (point (returnTransfer (injectionAt G s i p))) := by
  change Grid _ (spaceProjection (- ∑ j,injectionAt G s i p j))
  rw [map_neg,map_sum]
  exact (grid_sum _ (injection_grid G s i p)).neg

theorem return_limit (s : Sides) (p : G.Transfers) :
    Tendsto (fun i => returnTransfer (injectionAt G s i p)) atTop
      (𝓝 (returnTransfer (G.injection p))) := by
  simp_rw [insertion]
  have hc : Continuous (@returnTransfer n) :=
    (continuous_finset_sum _ (fun j _ => continuous_apply j)).neg
  exact hc.continuousAt.tendsto.comp (sample_tendsto s.positive s.shrink _)

theorem full_routing [Fintype E] [DecidableEq E] (R : WilsonIncidenceBasis G.Row)
    (z : Chart R) (hz : ∀ c, Grid (s.step i) (point (z c))) :
    (∀ e, Grid (s.step i) (point (R.flow (injectionAt G s i p) z e))) ∧
    (∀ k : Fin 4, (∑ e,(R.flow (injectionAt G s i p) z e k) • G.Row e) =
      fun j => injectionAt G s i p j k) :=
  ⟨flow_grid G R (injection_grid G s i p) hz,R.balance _ _⟩

theorem at_mark {q : G.Transfers} (h : G.Nonexceptional (G.injection q))
    (j : ↥G.marked) : point (q j) ≠ 0 := by
  have hu : ¬Disjoint ({j.val} : Finset (Fin n)) G.marked :=
    Finset.not_disjoint_iff.mpr ⟨j,Finset.mem_singleton_self _,j.property⟩
  simpa [injection,j.property,point] using h.2 _ hu

end UV.BoxLimit.Uniform
