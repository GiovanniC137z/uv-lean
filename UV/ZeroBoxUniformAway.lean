import UV.ZeroBoxUniformMesh

/-! A compact family of nonzero spatial transfers avoids the removed harmonic uniformly once the box is large. The sampled transfer is allowed to be discontinuous as a function of its target. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

variable {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [CompactSpace Y]

theorem eventually_all {P : ℕ → Y → Prop}
    (h : ∀ (i : ℕ → ℕ), Tendsto i atTop atTop → ∀ (z : ℕ → Y) b, Tendsto z atTop (𝓝 b) →
      ∀ᶠ j in atTop, P (i j) (z j)) :
    ∀ᶠ i in atTop, ∀ z, P i z := by
  by_contra hn
  rw [eventually_atTop] at hn
  push_neg at hn
  choose i hi z hz using hn
  have ht : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  obtain ⟨b,_,φ,hφ,hb⟩ := (isCompact_univ : IsCompact (univ : Set Y)).tendsto_subseq
    (x:=z) (fun _ => mem_univ _)
  obtain ⟨j,hj⟩ := (h (i ∘ φ) (ht.comp hφ.tendsto_atTop) (z ∘ φ) b hb).exists
  exact hz (φ j) hj

theorem away {J : Type} [Fintype J] {p : Y → J → V} (s : Sides) (hc : Continuous p)
    (hn : ∀ z j, point (p z j) ≠ 0) :
    ∀ᶠ i in atTop, ∀ z j, point (sample (s.step i) (p z j)) ≠ 0 := by
  apply eventually_all
  intro i hi z b hb
  apply Filter.eventually_all.mpr
  intro j
  have h := ((continuous_apply j).comp hc).continuousAt.tendsto.comp hb
  have ht : Tendsto (fun l => sample (s.step (i l)) (p (z l) j)) atTop (𝓝 (p b j)) := by
    have hd : Tendsto (fun l => sample (s.step (i l)) (p (z l) j) - p (z l) j)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => sample_error (s.positive _) _)
        (by simpa using (s.shrink.comp hi).const_mul 4)
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using hd.add h
  exact (spatial_continuous.continuousAt.tendsto.comp ht).eventually (eventually_ne_nhds (hn b j))

end UV.BoxLimit.Uniform
