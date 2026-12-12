import UV.CTPacketCharts

/-! Pair the two tree routings pointwise. A constrained line needs
one bounded end for each tree on which it lies. The product of the
two resulting independent chord bounds controls the square of the
full amplitude. Auxiliary edges carry external packet transfers and
are constrained in both trees. -/

noncomputable section
open Set Submodule MeasureTheory UV.CommonSink
open scoped Topology

namespace UV.SectorPlane
namespace CTPacketGraph
variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)

variable [Fintype E] [DecidableEq E]

def Budget (L : Set E) (F : E → OSFourSpace → ℝ) (δ : ℝ) (W : OSFourSpace → ℝ) (K : ℝ) :=
  ∀ e, e ∉ L → ∀ q (i j : Bool),
    (i = true → G.openEnd (G.src e) = false ∨ δ ≤ ‖(orderedPhotonChart q).2‖) →
    (j = true → G.openEnd (G.dst e) = false ∨ δ ≤ ‖(orderedPhotonChart q).2‖) →
    |F e q|^2 ≤ (if i then K else W q)*(if j then K else W q)

variable {G} {L : Set E} {F : E → OSFourSpace → ℝ} {δ : ℝ}
  {W : OSFourSpace → ℝ} {K : ℝ}

omit [Fintype E] in
private theorem edge_alloc {B D : WilsonIncidenceBasis G.Row}
    {S : Set E} (hs : G.Good S) (hb : G.Adapted B S) (hd : G.Adapted D S)
    (hboth : ∀ i, i ∈ B.tree → i ∈ D.tree → i ∈ S)
    (q : E → OSFourSpace) (hjoin : S = L ∪ G.safe δ q)
    (H : G.Budget L F δ W K) (i : E) (hi : i ∉ L) :
    |F i (q i)|^2 ≤ chartCap B W K q i * chartCap D W K q i := by
  let p := δ ≤ ‖(orderedPhotonChart (q i)).2‖
  let l := G.openEnd (G.src i) = false ∨ p
  let r := G.openEnd (G.dst i) = false ∨ p
  have a (h : i ∈ S) : l ∧ r := by
    rw [hjoin] at h
    rcases h.resolve_left hi with h | h
    · exact ⟨Or.inr h,Or.inr h⟩
    · exact ⟨Or.inl h.1,Or.inl h.2⟩
  have b (h : i ∉ S) (ht : i ∈ B.tree) : l ∨ r :=
    (hb.mixed hs h ht).imp Or.inl Or.inl
  have d (h : i ∉ S) (ht : i ∈ D.tree) : l ∨ r :=
    (hd.mixed hs h ht).imp Or.inl Or.inl
  have h : ((i ∈ B.tree → l) ∧ (i ∈ D.tree → r)) ∨ ((i ∈ D.tree → l) ∧ (i ∈ B.tree → r)) := by
    by_cases hs' : i ∈ S
    · exact Or.inl ⟨fun _ => (a hs').1,fun _ => (a hs').2⟩
    by_cases h1 : i ∈ B.tree
    · have hd' (h2 : i ∈ D.tree) : False := hs' (hboth i h1 h2)
      rcases b hs' h1 with h' | h'
      · exact Or.inl ⟨fun _ => h',fun h2 => (hd' h2).elim⟩
      · exact Or.inr ⟨fun h2 => (hd' h2).elim,fun _ => h'⟩
    by_cases h2 : i ∈ D.tree
    · rcases d hs' h2 with h' | h'
      · exact Or.inr ⟨fun _ => h',fun t => (h1 t).elim⟩
      · exact Or.inl ⟨fun t => (h1 t).elim,fun _ => h'⟩
    exact Or.inl ⟨fun t => (h1 t).elim,fun t => (h2 t).elim⟩
  have hB : (if decide (i ∈ B.tree) then K else W (q i)) = chartCap B W K q i := by
    simp only [decide_eq_true_eq,chartCap]
  have hD : (if decide (i ∈ D.tree) then K else W (q i)) = chartCap D W K q i := by
    simp only [decide_eq_true_eq,chartCap]
  rw [←hB,←hD]
  rcases h with h | h
  · exact H i hi _ _ _ (fun x => h.1 (of_decide_eq_true x)) (fun x => h.2 (of_decide_eq_true x))
  · rw [mul_comm]
    exact H i hi _ _ _ (fun x => h.1 (of_decide_eq_true x)) (fun x => h.2 (of_decide_eq_true x))

theorem paired_cost (R : WilsonIncidenceBasis G.Row) (q : E → OSFourSpace)
    (hs : G.Good (L ∪ G.safe δ q)) (hl : LinearIndepOn ℝ G.Row L)
    (H : G.Budget L F δ W K) (hw : ∀ x, 0 ≤ W x) (hk : 0 ≤ K)
    (haux : ∀ i ∈ L, ∀ x, |F i x| ≤ K) :
    ‖∏ i, F i (q i)‖ ≤ 2 * chartSum G.Row W K q := by
  obtain ⟨B,D,hB,hD,hb,hd,hboth⟩ := two_trees R hs hl subset_union_left
  have he (i) : |F i (q i)|^2 ≤ chartCap B W K q i * chartCap D W K q i := by
    by_cases hi : i ∈ L
    · simp only [chartCap,if_pos (show i ∈ B.tree from hB hi),if_pos (show i ∈ D.tree from hD hi)]
      rw [← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (haux i hi _) _
    exact edge_alloc hs hb hd hboth q rfl H i hi
  have h := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => sq_nonneg _) (fun i _ => he i)
  rw [Finset.prod_pow,Finset.prod_mul_distrib] at h
  rw [Real.norm_eq_abs,Finset.abs_prod,two_mul]
  apply le_trans _ (add_le_add (chart_sum_le B hw hk q) (chart_sum_le D hw hk q))
  have h0 (T : WilsonIncidenceBasis G.Row) : 0 ≤ chartCost T W K q :=
    Finset.prod_nonneg fun _ _ => by unfold chartCap; split <;> first | exact hk | exact hw _
  have arith (x y z : ℝ) (hy : 0≤y) (hz : 0≤z) (he : x^2 ≤ y*z) : x ≤ y+z := by
    nlinarith [sq_nonneg (y-z)]
  exact arith _ _ _ (h0 B) (h0 D) h

theorem paired_integral (R : WilsonIncidenceBasis G.Row) (b : Fin n → OSFourSpace)
    (hs : ∀ z, G.Good (L ∪ G.safe δ (R.flow b z))) (hl : LinearIndepOn ℝ G.Row L)
    (H : G.Budget L F δ W K) (hw : ∀ x, 0 ≤ W x) (hk : 0 ≤ K)
    (haux : ∀ i ∈ L, ∀ x, |F i x| ≤ K) (hm : ∀ i, Measurable (F i)) (hi : Integrable W) :
    let f := fun z : Chart R => ∏ i, F i (R.flow b z i)
    Measurable f ∧ Integrable f ∧ (∫ z, ‖f z‖) ≤ 2 * ∫ z : Chart R, chartSum G.Row W K (R.flow 0 z) := by
  intro f
  have hf : Measurable f := Finset.measurable_prod _ (fun i _ => (hm i).comp (R.measurable_flow b i))
  have hbound := (chart_sum_integrable R hi K b).const_mul 2
  have he (z : Chart R) : ‖f z‖ ≤ 2 * chartSum G.Row W K (R.flow b z) :=
    paired_cost R _ (hs z) hl H hw hk haux
  have hI : Integrable f := hbound.mono' hf.aestronglyMeasurable (ae_of_all _ he)
  refine ⟨hf,hI,(integral_mono hI.norm hbound he).trans_eq ?_⟩
  rw [integral_const_mul,chart_sum_invariant R hi K b]

end CTPacketGraph
end UV.SectorPlane
