import UV.ZeroBoxMajor

/-! Two-tree domination on actual sampled nonexceptional graphs. At each moving external momentum the base estimate uses the same external injection at unrounded chords. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable {v a δ : ℝ} (g : GradedGaugeCutoff v) (L : E → CTPhoton)
  (hv : 0<v) (ha : 0<a)

def lines (i : E) := (L i).value g a (G.openEnd (G.src i)) (G.openEnd (G.dst i))

def photon (a : ℝ) (b : Fin n → V) (z : Chart R) :=
  G.weight R (fun i => (L i).value g a) b z

def Far (δ : ℝ) (b : Fin n → V) :=
  ∀ U : Finset (Fin n),¬Disjoint U G.marked →
    (Fintype.card E:ℝ)*δ < ‖∑ j∈U,point (b j)‖

theorem photon_meas (b : Fin n → V) : Measurable (photon G R g L a b) :=
  Complex.continuous_ofReal.measurable.comp (Finset.measurable_prod _
    (fun i _ => ((L i).measurable g a _ _).comp (R.measurable_flow b i)))

include hv in
theorem photon_cont {b : ℕ → Fin n → V} {t : Fin n → V} (ht : Tendsto b atTop (𝓝 t))
    {z : ℕ → Chart R} {y : Chart R} (hy : Tendsto z atTop (𝓝 y))
    (h : ∀ i,point (R.flow t y i)≠0) :
    Tendsto (fun i => photon G R g L a (b i) (z i)) atTop (𝓝 (photon G R g L a t y)) := by
  apply Filter.Tendsto.ofReal
  apply tendsto_finset_prod
  intro i _
  exact (value_cont g hv (L i) _ _ a (h i)).tendsto.comp
    ((tendsto_pi_nhds.mp (flow_tendsto R ht hy)) i)

include hv ha

theorem paired {b : Fin n → V} (hδ : 0<δ) (hb : Far G δ b) (z : Chart R) :
    ‖photon G R g L a b z‖ ≤
      2*chartSum G.Row (W v a) (K v a δ) (R.flow b z) := by
  have hG : G.Good (∅ ∪ G.safe δ (R.flow b z)) := by
    rw [empty_union]; exact G.hard_good R b z hδ hb
  have hf : G.Budget ∅ (lines G g L (a:=a)) δ (W v a) (K v a δ) :=
    fun i _ => budget_at g hv ha hδ (L i) _ _
  unfold photon weight
  rw [Complex.norm_real]
  exact paired_cost R _ hG (linearIndepOn_empty _ _) hf (W_nn v a) (K_nn v a δ) (by simp)

theorem sampled {d : ℝ} (hd : 0<d) (hd' : d≤1) {b : Fin n → V}
    (hb : ∀ i,Grid d (point (b i))) (hδ : 0<δ) (ht : Far G δ b)
    (z : Chart R) (hn : ∀ i,point (R.flow b z i)≠0) :
    ‖photon G R g L a b (sample d ∘ z)‖ ≤ major R v a (K v a δ) (budget R) b z := by
  refine (paired G R g L hv ha hδ ht _).trans (mul_le_mul_of_nonneg_left
    (chart_compare (A:=G.Row) v (K v a δ) (budget R) (K_nn _ _ _) ?_) (by norm_num))
  intro i
  rw [enlarged,W,W,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sample_weight hd hd' ha G R hb z i (hn i)) (sq_nonneg _)

end UV.BoxLimit