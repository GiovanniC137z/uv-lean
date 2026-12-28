import UV.ZeroBoxCompare
import UV.ZeroBoxBudget
import UV.CTPacketFixed
import UV.ZeroBoxNull

/-! Each unrounded chart majorant is a product in independent chord variables. Its integral is translation invariant as the external momenta move, including arbitrary unbounded carrier coordinates within a fixed spatial neighborhood. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  {A : E → Fin n → ℝ} (R : WilsonIncidenceBasis A)

variable {a : ℝ} (v : ℝ) (ha : 0<a) (B C : ℝ)

def enlarged (v a C : ℝ) (x : V) := factor C a * W v a x

def major (v a B C : ℝ) (b : Fin n → V) (z : Chart R) :=
  2*chartSum A (enlarged v a C) B (R.flow b z)

include ha

theorem major_int (b : Fin n → V) : Integrable (major R v a B C b) :=
  (chart_sum_integrable R ((W_int ha v).const_mul (factor C a)) B b).const_mul _

theorem major_eq (b b' : Fin n → V) :
    (∫ z,major R v a B C b z) = ∫ z,major R v a B C b' z := by
  have hi : Integrable (enlarged v a C) := (W_int ha v).const_mul _
  unfold major
  rw [integral_const_mul,integral_const_mul,chart_sum_invariant R hi,
    chart_sum_invariant R hi B b']

omit ha in
theorem chart_cont {q : E → V} (h : ∀ i,point (q i)≠0) :
    ContinuousAt (chartSum A (enlarged v a C) B) q := by
  letI := allCharts A
  unfold chartSum
  apply tendsto_finset_sum
  intro D _
  unfold chartCost
  apply tendsto_finset_prod
  intro i _
  by_cases hi : i ∈ D.tree
  · simp only [chartCap,if_pos hi]
    exact continuousAt_const
  simp only [chartCap,if_neg hi,enlarged]
  have hu : ContinuousAt (fun p : E → V => W v a (p i)) q :=
    (W_cont v a (h i)).tendsto.comp ((continuous_apply i).tendsto q)
  exact continuousAt_const.mul hu

omit ha in
theorem chart_compare {q r : E → V} (hb : 0≤B)
    (h : ∀ i,W v a (q i) ≤ enlarged v a C (r i)) :
    chartSum A (W v a) B q ≤ chartSum A (enlarged v a C) B r := by
  letI := allCharts A
  unfold chartSum
  refine Finset.sum_le_sum fun D _ => ?_
  apply Finset.prod_le_prod
  · intro i _
    unfold chartCap
    split
    · exact hb
    · exact W_nn _ _ _
  intro i _
  unfold chartCap
  split
  · exact le_rfl
  · exact h i

omit ha in
theorem flow_tendsto {b : ℕ → Fin n → V} {t : Fin n → V} (ht : Tendsto b atTop (𝓝 t))
    {z : ℕ → Chart R} {y : Chart R} (hy : Tendsto z atTop (𝓝 y)) :
    Tendsto (fun i => R.flow (b i) (z i)) atTop (𝓝 (R.flow t y)) :=
  tendsto_pi_nhds.mpr fun i => ((flow_cont R i).tendsto (t,y)).comp (ht.prodMk_nhds hy)

end UV.BoxLimit