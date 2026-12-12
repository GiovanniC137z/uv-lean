import UV.CTPacketEstimate

/-! Absolute photon bound with open and closed charged ends and
fixed injections. The constant is independent of all kinematics
inside the compact nonexceptional set. -/

noncomputable section
open Set Submodule MeasureTheory UV.CommonSink
open scoped Topology

namespace UV.SectorPlane
namespace CTPacketGraph
variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)

variable [Fintype E] [DecidableEq E] (R : WilsonIncidenceBasis G.Row)
  {L : E → Bool → Bool → OSFourSpace → ℝ}

def weight (L : E → Bool → Bool → OSFourSpace → ℝ) (b : Fin n → OSFourSpace) (z : Chart R) : ℂ :=
  (∏ i, L i (G.openEnd (G.src i)) (G.openEnd (G.dst i)) (R.flow b z i) : ℝ)

theorem fixed (hL : CTPacketInput L) (K : Set (Fin n → OSFourSpace)) (hc : IsCompact K)
    (h : ∀ b ∈ K, G.Nonexceptional b) :
    ∃ C : ℝ, ∀ b ∈ K, Measurable (G.weight R L b) ∧ Integrable (G.weight R L b) ∧
      (∫ z, ‖G.weight R L b z‖) ≤ C := by
  obtain ⟨δ,hδ,ht⟩ := G.threshold K hc h
  obtain ⟨W,B,_,hi,hw,hk,hb⟩ := hL.budget δ hδ
  let F := fun i => L i (G.openEnd (G.src i)) (G.openEnd (G.dst i))
  have H : G.Budget ∅ F δ W B := fun i _ => hb i _ _
  refine ⟨2 * ∫ z : Chart R, chartSum G.Row W B (R.flow 0 z),fun b hk' => ?_⟩
  have hs (z : Chart R) : G.Good (∅ ∪ G.safe δ (R.flow b z)) := by
    rw [empty_union]
    exact G.hard_good R b z hδ (ht b hk')
  obtain ⟨hm,hI,hM⟩ := paired_integral R b hs (linearIndepOn_empty _ _) H hw hk
    (by simp) (fun i => hL.measurable i _ _) hi
  refine ⟨Complex.continuous_ofReal.measurable.comp hm,hI.ofReal,?_⟩
  simpa only [weight,Complex.norm_real,F] using hM

theorem point (hL : CTPacketInput L) {b : Fin n → OSFourSpace} (hb : G.Nonexceptional b) :
    Measurable (G.weight R L b) ∧ Integrable (G.weight R L b) := by
  obtain ⟨_,h⟩ := G.fixed R hL {b} isCompact_singleton (by simpa)
  exact ⟨(h b rfl).1,(h b rfl).2.1⟩

end CTPacketGraph
end UV.SectorPlane
