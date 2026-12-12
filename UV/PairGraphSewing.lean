import UV.PairProperOrders
import UV.PairSourceMatch
import UV.ThermalPairPhysicalTimeCycle

/-! Conservation and normalization of bare thermal pair diagrams.
All momenta are on the full reciprocal lattices. An external photon
has its own transverse unit polarization and its own measured curl. -/

noncomputable section
open Classical Real UV.SectorPlane Filter
open scoped Topology RealInnerProductSpace
namespace UV.ThermalPair.Smeared.Interaction.Cube
variable {n p : ℕ}

namespace LinkedShape

open MeasureTheory AddCircle Graph
variable (D : LinkedShape n p) (A : D.Labels) {β : ℝ} [Fact (0<β)]

/-- A physical test transfer enters one marked slot and leaves another.
The two endpoints need not lie on the same charged cycle. -/
def insertion (i j : Fin n) (K : Transfer) : D.External :=
  fun v l => (if physicalOrder D.val.1 ⟨v,l⟩ = i then K else 0) -
    (if physicalOrder D.val.1 ⟨v,l⟩ = j then K else 0)

theorem balanced_test (i j : Fin n) (K : Transfer) :
    ∑ v, ∑ l, D.insertion i j K v l = 0 := by
  let h := fun s : Fin n => (if s=i then K else 0) - (if s=j then K else 0)
  have e := (physicalOrder D.val.1).sum_comp h
  rw [Fintype.sum_sigma] at e
  exact e.trans (by simp [h,Finset.sum_sub_distrib])

abbrev Spins := (v : PairCycle D.val.1) → Fin (pairCycleTail D.val.1 v+2) → Fin 4
abbrev Chord := MomentumNetwork.Chords D.tree → Transfer

def timeCycle (spin : D.Spins) (d u m : ℝ) (c : D.Chord)
    (v : PairCycle D.val.1) (p₀ : OrderedHopWinding) :=
  let l := markedRoute D.network D.marks D.tree A.ext A.rev spin c v
  ∫ t : Fin (pairCycleTail D.val.1 v+2) → AddCircle β,
    ∏ i, (l i).circle d u m p₀ (t i - t (finRotate _ i))
      ∂Measure.pi (fun _ => haarAddCircle (T:=β))

def photonTree (t d r : ℝ) (c : D.Chord) : ℂ :=
  let b := fun v => ∑ i, A.ext v i
  ((∏ e : (↥D.tree), magneticLine t d r (D.network.route D.tree b c e.val)) *
    (∏ j : MomentumNetwork.Chords D.tree, magneticLine t d r (c j)) : ℝ)

/-- From one ordinary thermal time variable per paired vertex to
the sum over all locally conserved Fourier assignments. The exponent
of the time normalization is the actual number of vertices. -/
theorem full_time_assignment {d r u m : ℝ} (hd : 0<d) (hr : 0<r) (hu : 0<u) (hm : 0<m)
    (spin : D.Spins) :
    let P := D.photonTree A (2*π/β) d r
    let C := D.timeCycle (β:=β) A spin d u m
    let F := fun f : D.States A => Flow.product D.network D.marks A.ext (2*π/β) d r u m f A.rev
    Summable (fun c => ‖P c * ∏ v, ∑' p₀, C c v p₀‖) ∧
      Summable (fun f => ‖F f‖) ∧
      (∑' c, P c * ∏ v, ∑' p₀, C c v p₀) = ((β:ℂ)⁻¹)^n * ∑' f,F f := by
  intro P C F
  let t := 2*π/β
  let b := fun v => ∑ i,A.ext v i
  let L := markedCycles D.network D.marks D.tree A.ext A.rev
  let B := Graph.amplitude D.network D.tree b L t d r u m
  have z (a : PairGraphVariables D.routed) : F (D.route A a) = B a :=
    flow_product D.network D.marks A.ext A.rev D.spanning D.root A.balanced t d r u m a
  have h := marked_graph_time_sum (β:=β) hd hr hu hm D.network D.marks D.tree A.ext A.rev spin
  have ht : 0 < t := div_pos (by positivity) (Fact.out : 0 < β)
  have hs : Summable (fun f => ‖F f‖) := by
    apply (D.route A).summable_iff.mp
    simp only [Function.comp_def,z]
    exact (Graph.absolute D.network D.tree b L ht hd hr hu hm).1
  have hz : (∑' f, F f) = ∑' a, B a := by
    rw [←(D.route A).tsum_eq F]
    exact tsum_congr z
  have hw : (∏ v : PairCycle D.val.1, (β:ℂ)⁻¹^(pairCycleTail D.val.1 v+2)) = (β:ℂ)⁻¹^n := by
    rw [Finset.prod_pow_eq_pow_sum,pair_cycle_vertex_count]
  rw [hz,←hw]
  have ct (c : D.Chord) (v : PairCycle D.val.1) (a : OrderedHopWinding) :
      C c v a = let l := markedRoute D.network D.marks D.tree A.ext A.rev spin c v
                chargedCycleTime (β:=β) (l 0) (l 1) (fun j : Fin (pairCycleTail D.val.1 v) =>
                  l ⟨j.val+2,Nat.add_lt_add_right j.isLt 2⟩) d u m a :=
    charged_cycle_cube (β:=β) (markedRoute D.network D.marks D.tree A.ext A.rev spin c v) d u m a
  simp_rw [ct]
  exact ⟨h.1,hs,h.2⟩

end LinkedShape
end UV.ThermalPair.Smeared.Interaction.Cube
