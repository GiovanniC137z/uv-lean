import UV.ZeroBoxFixed

/-! One threshold works eventually for every marked cut. Nonexceptionality is needed at the limiting transfers only. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)

omit [DecidableEq E] in
theorem far_eventually {b : ℕ → Fin n → V} {t : Fin n → V} (ht : Tendsto b atTop (𝓝 t))
    (hn : G.Nonexceptional t) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ i in atTop,Far G δ (b i) := by
  classical
  obtain ⟨δ,hδ,hh⟩ := G.threshold {t} isCompact_singleton (by simpa)
  refine ⟨δ,hδ,eventually_all.mpr ?_⟩
  intro U
  by_cases hU : Disjoint U G.marked
  · exact Eventually.of_forall fun _ h => (h hU).elim
  have h := hh t (mem_singleton _) U hU
  have hc : Continuous (fun y : Fin n → V => ‖∑ j∈U,point (y j)‖) :=
    (continuous_finset_sum _ (fun j _ => spatial_continuous.comp (continuous_apply j))).norm
  exact (((hc.tendsto t).comp ht).eventually (lt_mem_nhds h)).mono fun _ h' _ => h'

omit [DecidableEq E] in
theorem far_ne {δ : ℝ} {t : Fin n → V} (hδ : 0<δ) (h : Far G δ t)
    (hu : ∀ i,i∉G.marked → t i=0) : G.Nonexceptional t := by
  exact ⟨hu,fun U hU => norm_pos_iff.mp (lt_of_le_of_lt (by positivity) (h U hU))⟩

theorem major_tendsto {b : ℕ → Fin n → V} {t : Fin n → V} (ht : Tendsto b atTop (𝓝 t))
    (hn : G.Nonexceptional t) (v a B C : ℝ) :
    ∀ᵐ z : Chart R,Tendsto (fun i => major R v a B C (b i) z)
      atTop (𝓝 (major R v a B C t z)) := by
  filter_upwards [ae_nonzero G R hn] with z hz
  have he := flow_tendsto R ht (tendsto_const_nhds (x:=z))
  exact ((chart_cont (A:=G.Row) v B C (a:=a) hz).tendsto.comp he).const_mul _

end UV.BoxLimit