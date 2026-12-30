import UV.ZeroBoxUniformCuts
import UV.ZeroBoxUniformResult

/-! The source convergence, cut gap and unit polarizations now use a single rounded family of marked transfers. All remaining spatial momenta are routed from these and the independent lattice chords. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

open Source
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
  (L : E → CTPhoton) {T : Type} [Fintype T] [DecidableEq T]
  {v a : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (M : GradedMatterModel ι)
  (D : (c : Option (Fin n)) → CornerData (chargeRole G L c (T:=T)))
  {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
  {y : ((Observation ↥G.marked × (Fin n → V)) × Chart R) → T → V} (hy : Continuous y)
  {w : ((Observation ↥G.marked × (Fin n → V)) × Chart R) → ℂ} (hw : Amplitude M g a (transfer G R) w)
  (s : Sides)
include hv ha hy hw

theorem single_grid [CompactSpace Y] {p : Y → G.Transfers} (hp : Continuous p)
    (hn : ∀ z,G.Nonexceptional (G.injection (p z)))
    {b : ↥G.marked → Spatial → Pol}
    (hc : ∀ z j,ContinuousAt (b j) (point (p z j))) (hb : ∀ j v,⟪v,(b j v).val⟫ = 0) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ z, Far G δ (injectionAt G s i (p z)) ∧
      G.Nonexceptional (injectionAt G s i (p z)) ∧
      ∀ j : ↥G.marked, point (injectionAt G s i (p z) j) ≠ 0 ∧
        ⟪point (injectionAt G s i (p z) j),
          ((observe b (sample (s.step i) ∘ p z)).2 j).val⟫ = 0) ∧
    Continuous (fun z => bulk G R L g M D a y w (observe b (p z)) (G.injection (p z))) ∧
    TendstoUniformly (fun i z => box G R L g M D a y w (s.step i)
      (observe b (sample (s.step i) ∘ p z)) (injectionAt G s i (p z)))
      (fun z => bulk G R L g M D a y w (observe b (p z)) (G.injection (p z))) atTop := by
  obtain ⟨δ,hδ,hs⟩ := marked_cuts G s hp hn
  obtain ⟨hz,hu,hf⟩ := source_polarized G R L g hv ha M D hy hw s
    ((injection_cont G).comp hp) (fun z => (hn z).1) hn hp
    (fun z => at_mark G (hn z)) hc hb
  refine ⟨⟨δ,hδ,?_⟩,hu,?_⟩
  · filter_upwards [hs,hz] with i h1 h2
    intro z
    refine ⟨(h1 z).1,(h1 z).2,fun j => ?_⟩
    rw [marked]
    exact h2 z j
  simp_rw [insertion]
  exact hf

end UV.BoxLimit.Uniform
