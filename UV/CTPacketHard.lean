import UV.CTPacketBases

/-! Nonexceptional transfers force every cut separating marked
vertices to contain a hard edge. The threshold is uniform over
compact sets. No spanning tree is chosen before the momentum
variables are fixed. -/

noncomputable section
open Set Submodule MeasureTheory UV.CommonSink
open scoped Topology

namespace UV.SectorPlane
namespace CTPacketGraph
variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)

theorem spatial_continuous : Continuous (fun x => (orderedPhotonChart x).2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  simpa only [ordered_photon_chart_space] using
    (show Continuous (fun x => (orderedPhotonChart x).2 i) by
      simp_rw [ordered_photon_chart_space]
      exact PiLp.continuous_apply 2 _ _)

variable [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem threshold (K : Set (Fin n → OSFourSpace)) (hc : IsCompact K)
    (h : ∀ b ∈ K, G.Nonexceptional b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ b ∈ K, ∀ U : Finset (Fin n), ¬Disjoint U G.marked →
      (Fintype.card E : ℝ)*δ < ‖∑ j ∈ U, (orderedPhotonChart (b j)).2‖ := by
  classical
  by_cases hn : K.Nonempty
  · suffices H : ∀ L : Finset (Finset (Fin n)), ∃ δ : ℝ, 0<δ ∧ ∀ b ∈ K, ∀ U ∈ L, ¬Disjoint U G.marked →
        (Fintype.card E : ℝ)*δ < ‖∑ j ∈ U, (orderedPhotonChart (b j)).2‖ by
      simpa using H Finset.univ
    intro L
    induction L using Finset.induction with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | insert U L _ ih =>
      obtain ⟨η,hη,ha⟩ := ih
      by_cases hu : Disjoint U G.marked
      · exact ⟨η,hη,fun b hb V hv hv' => ha b hb V
          ((Finset.mem_insert.mp hv).resolve_left (by rintro rfl; contradiction)) hv'⟩
      let f := fun b : Fin n → OSFourSpace => ‖∑ j ∈ U, (orderedPhotonChart (b j)).2‖
      have hf : Continuous f := (continuous_finset_sum _ (fun i _ =>
        spatial_continuous.comp (continuous_apply i))).norm
      obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hn hf.continuousOn
      have hpos : 0 < f y := norm_pos_iff.mpr ((h y hy).2 U hu)
      let N := (Fintype.card E : ℝ)
      have hN : 0 ≤ N := Nat.cast_nonneg _
      let δ := min η (f y / (N+1))
      have hδ : 0 < δ := lt_min hη (by positivity)
      refine ⟨δ,hδ,fun b hb V hv hv' => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hV
      · have he : δ*(N+1) ≤ f y := (le_div_iff₀ (by positivity : 0<N+1)).mp (min_le_right _ _)
        exact (show N*δ < f y by nlinarith).trans_le (hmin hb)
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hN).trans_lt (ha b hb V hV hv')
  · exact ⟨1,zero_lt_one,fun b hb => (hn ⟨b,hb⟩).elim⟩

private def cutSign (U : Finset (Fin n)) : Option (Fin n) → ℝ
  | none => 0
  | some i => if i ∈ U then 1 else 0

private theorem cut_axis (U : Finset (Fin n)) (v : Option (Fin n)) :
    ∑ j ∈ U, ctVertexAxis v j = cutSign U v := by
  cases v <;> simp [ctVertexAxis,cutSign]

theorem cut_balance (R : WilsonIncidenceBasis G.Row) (b : Fin n → OSFourSpace) (z : Chart R)
    (U : Finset (Fin n)) :
    (∑ j ∈ U, (orderedPhotonChart (b j)).2) =
      ∑ i, (cutSign U (G.dst i) - cutSign U (G.src i)) • (orderedPhotonChart (R.flow b z i)).2 := by
  have h (j : Fin n) :
      (orderedPhotonChart (b j)).2 = ∑ i, G.Row i j • (orderedPhotonChart (R.flow b z i)).2 := by
    ext l
    have hc := congrFun (R.balance b z l.succ) j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hc
    rw [ordered_photon_chart_space,←hc]
    change _ = (EuclideanSpace.proj l : Spatial →L[ℝ] ℝ) (∑ i, G.Row i j • (orderedPhotonChart (R.flow b z i)).2)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [ordered_photon_chart_space,mul_comm]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_smul]
  simp only [G.row,Pi.sub_apply,Finset.sum_sub_distrib,cut_axis]

def safe (δ : ℝ) (q : E → OSFourSpace) : Set E :=
  {e | δ ≤ ‖(orderedPhotonChart (q e)).2‖ ∨
    (G.openEnd (G.src e) = false ∧ G.openEnd (G.dst e) = false)}

theorem hard_good (R : WilsonIncidenceBasis G.Row) (b : Fin n → OSFourSpace) (z : Chart R)
    {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ U : Finset (Fin n), ¬Disjoint U G.marked →
      (Fintype.card E : ℝ)*δ < ‖∑ j ∈ U, (orderedPhotonChart (b j)).2‖) :
    G.Good (G.safe δ (R.flow b z)) := by
  classical
  refine ⟨fun _ a d => Or.inr ⟨a,d⟩,fun i hi => ?_⟩
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  let U := Finset.univ.filter fun j => f (ctVertexAxis (some j)) ≠ 0
  have hu : ¬Disjoint U G.marked := Finset.not_disjoint_iff.mpr ⟨i,by simp [U,hf],hi⟩
  have hc (v : Option (Fin n)) : cutSign U v = if f (ctVertexAxis v) = 0 then 0 else 1 := by
    cases v <;> simp [cutSign,U]
  have h := ht U hu
  rw [G.cut_balance R b z] at h
  apply h.not_ge
  apply (norm_sum_le _ _).trans
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro e _
  by_cases he : δ ≤ ‖(orderedPhotonChart (R.flow b z e)).2‖
  · have hz : f (G.Row e) = 0 := hk (subset_span (mem_image_of_mem _ (show e ∈ G.safe δ _ from Or.inl he)))
    rw [G.row,map_sub,sub_eq_zero] at hz
    simp only [hc,hz,sub_self,zero_smul,norm_zero]
    exact hδ.le
  · have hle := le_of_not_ge he
    rw [hc,hc]
    split_ifs <;> simp [hle,hδ.le]

end CTPacketGraph
end UV.SectorPlane
