import UV.ZeroBoxUniformRoute

/-! Every marked cut stays separated from zero, simultaneously over the rounded external family and over all sufficiently large boxes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

variable {E : Type} {n : ℕ} [Fintype E] (G : CTPacketGraph E n)
    {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [CompactSpace Y]

theorem separated (s : Sides) {t : Y → Fin n → V} (ht : Continuous t)
    (hn : ∀ z,G.Nonexceptional (t z)) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ z,Far G δ (t z)) ∧
      ∀ᶠ i in atTop, ∀ z, Far G δ (s.snap i (t z)) := by
  obtain ⟨δ,hδ,h⟩ := G.threshold (range t) (isCompact_range ht)
    (by rintro _ ⟨z,rfl⟩; exact hn z)
  refine ⟨δ,hδ,(fun z => h _ (mem_range_self z)),eventually_all ?_⟩
  intro i hi z b hb
  have hl := s.follow hi ((ht.tendsto b).comp hb)
  apply Filter.eventually_all.mpr
  intro U
  by_cases he : Disjoint U G.marked
  · exact .of_forall fun _ h' => (h' he).elim
  have hc : Continuous (fun x : Fin n → V => ‖∑ j∈U,point (x j)‖) :=
    (continuous_finset_sum _ (fun j _ => spatial_continuous.comp (continuous_apply j))).norm
  have lo := h _ (mem_range_self b) U he
  exact (((hc.tendsto _).comp hl).eventually (lt_mem_nhds lo)).mono fun _ hh _ => hh

theorem marked_cuts (s : Sides) {p : Y → G.Transfers} (hp : Continuous p)
    (hn : ∀ z,G.Nonexceptional (G.injection (p z))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ z, Far G δ (injectionAt G s i (p z)) ∧
      G.Nonexceptional (injectionAt G s i (p z)) := by
  obtain ⟨δ,hδ,_,h⟩ := separated G s ((injection_cont G).comp hp) hn
  refine ⟨δ,hδ,h.mono (fun i hi z => ?_)⟩
  have hf : Far G δ (injectionAt G s i (p z)) := by rw [insertion];exact hi z
  exact ⟨hf,far_ne G hδ hf (fun j hj => by simp [injectionAt,injection,hj])⟩

end UV.BoxLimit.Uniform
