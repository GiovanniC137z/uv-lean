import UV.OpticalEndpointInfiniteSplit

/-! The spatial projection of every conserved edge is independent of the extra coordinate, for any tree routing and any external injection. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open UV.CommonSink UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} {A : E → Fin n → ℝ}

variable [Fintype E] [DecidableEq E] (B : WilsonIncidenceBasis A)

abbrev SpatialChart := B.Chord→Spatial
abbrev Dummy := B.Chord→ℝ

def inject {J : Type} (x : J→Spatial) (j : J) := pack 0 (x j)
def induce {J : Type} (x : J→ℝ) (j : J) := pack (x j) 0

def flow (b : Fin n→Spatial) (z : SpatialChart B) (i : E) :=
  space (B.flow (inject b) (inject z) i)

theorem flow_component (b c : Fin n→OSFourSpace) (x y : Chart B) (i : E) (k : Fin 4)
    (a : ∀ j,b j k=c j k) (u : ∀ j,x j k=y j k) :
    B.flow b x i k=B.flow c y i k := by
  by_cases h : i∈B.tree
  · change B.flow b x (⟨i,h⟩:B.tree) k=B.flow c y (⟨i,h⟩:B.tree) k
    rw [B.tree_flow,B.tree_flow,B.onTree_component,B.onTree_component]
    simp_rw [a,u]
  · change B.flow b x (⟨i,h⟩:B.Chord) k=B.flow c y (⟨i,h⟩:B.Chord) k
    rw [B.chord_flow,B.chord_flow,u]

theorem flow_space (b : Fin n→OSFourSpace) (x : Chart B) (i : E) :
    space (B.flow b x i)=flow B (space ∘ b) (space ∘ x) i := by
  ext k
  rw [flow,space,space,ordered_photon_chart_space,ordered_photon_chart_space]
  apply flow_component
  · intro j;rw [inject,pack_succ,Function.comp_apply,space,ordered_photon_chart_space]
  · intro j;rw [inject,pack_succ,Function.comp_apply,space,ordered_photon_chart_space]

theorem flow_time (b : Fin n→OSFourSpace) (x : Chart B) (i : E) :
    B.flow b x i 0=B.flow (induce fun j=>b j 0) (induce fun j=>x j 0) i 0 := by
  apply flow_component <;> intro j <;> rw [induce,time_pack]

theorem inject_m {J : Type} : Measurable (inject (J:=J)) :=
  measurable_pi_lambda _ fun k=>orderedPhotonChart.symm.measurable.comp
    (measurable_const.prodMk (measurable_pi_apply k))

theorem flow_fixed_m (b : Fin n→Spatial) (i : E) :
    Measurable (fun z:SpatialChart B=>flow B b z i) :=
  (measurable_snd.comp orderedPhotonChart.measurable).comp
    ((B.measurable_flow _ i).comp inject_m)

end ContinuousLoop

end UV.OpticalMoment
