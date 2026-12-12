import UV.CTPacketCharged

/-! Compactness is required only of the spatial injections at the marked
vertices. The external carrier frequencies can run through the whole
real line. The grounded vertex is marked, so every nontrivial spatial
cut has a representative on the non-grounded side. -/

noncomputable section
open Set MeasureTheory UV.CommonSink

namespace UV.SectorPlane.CTPacketGraph

variable {E : Type} {n : ℕ} (G : CTPacketGraph E n) [Fintype E]

/-- Take the minimum over the compact sets of spatial cut norms.
The extra unit value also covers an empty packet family or a single mark. -/
private theorem spatial_threshold (T : Set (Fin n → Spatial)) (hc : IsCompact T)
    (hn : ∀ b ∈ T, ∀ U : Finset (Fin n), ¬Disjoint U G.marked → (∑ j ∈ U, b j) ≠ 0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b ∈ T, ∀ U : Finset (Fin n), ¬Disjoint U G.marked →
      (Fintype.card E : ℝ)*δ < ‖∑ j ∈ U, b j‖ := by
  classical
  let Cuts := {U : Finset (Fin n) // ¬Disjoint U G.marked}
  let f (i : Cuts) (b : Fin n → Spatial) := ‖∑ j ∈ i.val, b j‖
  let D := ⋃ i : Cuts, f i '' T
  have hD : IsCompact D := isCompact_iUnion (fun i =>
    hc.image (continuous_finset_sum _ (fun j _ => continuous_apply j)).norm)
  obtain ⟨a,ha,hm⟩ := (hD.insert 1).exists_isMinOn (insert_nonempty _ _) continuousOn_id
  have hp : 0<a := by
    rcases ha with rfl|ha
    · exact zero_lt_one
    · obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      obtain ⟨b,hb,rfl⟩ := hi
      exact norm_pos_iff.mpr (hn b hb i.val i.property)
  let N := (Fintype.card E : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let δ := a/(N+1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,fun b hb U hu => ?_⟩
  have hl : a ≤ f ⟨U,hu⟩ b :=
    hm (mem_insert_of_mem _ (mem_iUnion.mpr ⟨⟨U,hu⟩,mem_image_of_mem _ hb⟩))
  have he : δ*(N+1)=a := div_mul_cancel₀ a (by positivity : N+1≠0)
  exact lt_of_lt_of_le (show N*δ < a by nlinarith) hl

variable [DecidableEq E] (R : WilsonIncidenceBasis G.Row)

/-- Hard spatial cuts give a common absolute bound independently of
the chosen frequency injection. -/
theorem spatial_photons {L : E → Bool → Bool → OSFourSpace → ℝ} (hL : CTPacketInput L)
    (T : Set (Fin n → Spatial)) (hc : IsCompact T)
    (hn : ∀ b ∈ T, ∀ U : Finset (Fin n), ¬Disjoint U G.marked → (∑ j ∈ U, b j) ≠ 0) :
    ∃ C : ℝ, ∀ b : Fin n → OSFourSpace, (fun j => (orderedPhotonChart (b j)).2) ∈ T →
      Measurable (G.weight R L b) ∧ Integrable (G.weight R L b) ∧
      (∫ z, ‖G.weight R L b z‖) ≤ C := by
  obtain ⟨δ,hδ,ht⟩ := G.spatial_threshold T hc hn
  obtain ⟨W,B,_,hi,hw,hk,hb⟩ := hL.budget δ hδ
  let F := fun i => L i (G.openEnd (G.src i)) (G.openEnd (G.dst i))
  have H : G.Budget ∅ F δ W B := fun i _ => hb i _ _
  refine ⟨2 * ∫ z : Chart R, chartSum G.Row W B (R.flow 0 z),fun b h => ?_⟩
  have hs (z : Chart R) : G.Good (∅ ∪ G.safe δ (R.flow b z)) := by
    rw [empty_union]
    exact G.hard_good R b z hδ (ht _ h)
  obtain ⟨hm,hI,hM⟩ := paired_integral R b hs (linearIndepOn_empty _ _) H hw hk
    (by simp) (fun i => hL.measurable i _ _) hi
  refine ⟨Complex.continuous_ofReal.measurable.comp hm,hI.ofReal,?_⟩
  simpa only [weight,Complex.norm_real,F] using hM

variable {Q S P K ι C O : Type*} [MeasurableSpace Q] [MeasurableSpace S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype C] [Fintype O]
  {v a : ℝ} (g : GradedGaugeCutoff v) (line : E → CTPhoton)
  (M : GradedMatterModel ι)

/-- Full charged and photon integral, uniform over a compact family
of nonexceptional spatial transfers and arbitrary carrier frequencies.
For the physical injections the unmarked entries are zero. -/
theorem spatial_uniform (hv : 0<v) (ha : 0<a)
    (T : Set (Fin n → Spatial)) (hc : IsCompact T)
    (hn : ∀ b ∈ T, ∀ U : Finset (Fin n), ¬Disjoint U G.marked → (∑ j ∈ U, b j) ≠ 0)
    (U : C → CTRootedSource (Q × S × Chart R) P K) (k : C → K) (X : C → ThinCurrentPlane)
    (marks : C → List (CTJointObservation (Q × S × Chart R) P))
    (B : O → CTRootedSource (Q × S × Chart R) P K) (e : O → CTExternal ι (Q × S × Chart R) P K)
    (r : C → Q × S × Chart R → ℝ) (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Icc (0:ℝ) 1) (μ : Measure S) [IsFiniteMeasure μ] :
    let ν := (μ.prod (volume : Measure (Chart R))).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ A : ℝ, ∀ y (b : Fin n → OSFourSpace), (fun j => (orderedPhotonChart (b j)).2) ∈ T →
      let F := ctChargedGraph M U k X marks B e r y
        (G.weight R (fun i => (line i).value g a) b)
      Integrable F ν ∧ (∫ z, ‖F z‖ ∂ν) ≤ A := by
  intro ν
  obtain ⟨A,h⟩ := G.spatial_photons R (CTPhoton.packet_input g line hv ha) T hc hn
  obtain ⟨D,hD,hj⟩ := ct_charged_weight M U k X marks B e r hr hI μ volume
  refine ⟨A*D,fun y b hb => ?_⟩
  obtain ⟨hm,hi,hd⟩ := h b hb
  have ht := hj y _ hm hi
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right hd hD)⟩

end UV.SectorPlane.CTPacketGraph
