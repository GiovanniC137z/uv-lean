import UV.ZeroBoxUniformAxes
import UV.ZeroBoxUniformIntegral

/-! External transverse directions are independent parameters in the source theorem. Local continuity at the chosen nonzero spatial transfers suffices for any moving family of lattice data. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

variable {J : Type}

abbrev Observation (J : Type) := (J → V) × (J → Pol)

def observe (b : J → Spatial → Pol) (p : J → V) : Observation J :=
  (p,fun j => b j (point (p j)))

theorem observe_at {b : J → Spatial → Pol} {p : J → V}
    (h : ∀ j,ContinuousAt (b j) (point (p j))) : ContinuousAt (observe b) p := by
  refine continuousAt_id.prodMk (continuousAt_pi.mpr (fun j => ?_))
  exact (h j).comp (f:=fun q : J → V => point (q j))
    (spatial_continuous.comp (continuous_apply j : Continuous fun q : J → V => q j)).continuousAt

theorem observe_limit {b : J → Spatial → Pol} {p : J → V}
    (h : ∀ j,ContinuousAt (b j) (point (p j))) {u : ℕ → J → V}
    (hp : Tendsto u atTop (𝓝 p)) :
    Tendsto (fun i => observe b (u i)) atTop (𝓝 (observe b p)) :=
  (observe_at h).tendsto.comp hp

theorem component {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] {E ι : Type} [Fintype ι] [DecidableEq ι]
    {v : ℝ} (M : GradedMatterModel ι) (g : GradedGaugeCutoff v) (a : ℝ) (q : Z → E → V)
    {x : Z → Observation J} (hx : Continuous x) (j : J) (k : Fin 3) :
    Amplitude M g a q (fun z => (((x z).2 j).val k : ℂ)) := by
  exact .unit (fun z => (x z).2 j) (((continuous_apply j).comp hx.snd).subtype_val) k

theorem read_unit (b : J → Spatial → Pol) (p : J → V) (j : J) :
    ‖((observe b p).2 j).val‖ = 1 := ((observe b p).2 j).property

theorem read_transverse {b : J → Spatial → Pol} (h : ∀ j p,⟪p,(b j p).val⟫ = 0)
    (p : J → V) (j : J) :
    ⟪point ((observe b p).1 j),((observe b p).2 j).val⟫ = 0 := h j _

theorem realize {p : J → V} (hp : ∀ j,point (p j) ≠ 0)
    {x : J → Pol} (hx : ∀ j,⟪point (p j),(x j).val⟫ = 0) :
    ∃ b : J → Spatial → Pol, (∀ j v,⟪v,(b j v).val⟫ = 0) ∧
      (∀ j,ContinuousAt (b j) (point (p j))) ∧ observe b p = (p,x) := by
  refine ⟨fun j => steer (x j),fun j => perpendicular (x j),
    fun j => (local_chart (hp j) (hx j)).2.1, ?_⟩
  exact Prod.ext rfl (funext fun j => steer_fixed (hx j))

end UV.BoxLimit.Uniform
