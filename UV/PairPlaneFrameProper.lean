import UV.PairPlaneFrameGraph
import UV.PairPlaneFrameAlgebra

/-! Finite sums of actual proper diagrams in continuously varying angular data. The charged measure and photon routing are those of the ray theorem. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

open scoped Matrix.Norms.L2Operator
variable {d : ℕ} (T : Momentum →ₗᵢ[ℝ] Y d) {L : ℝ} (hL : 0<L)
    (N : ℕ → ℕ) (G : ∀ n,Fin (N n) → Diagram)
    (c : ∀ n,Fin 3 → Fin 3 → Fin (N n) → ℂ)

variable {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]

theorem proper_joint (D : Diagram) {e u v : Z → Direction}
    (he : Continuous e) (hu : Continuous u) (hv : Continuous v) :
    ∃ f : C(ℝ × Z,ℂ), ∀ r z, contribution T hL D (e z) (u z) (v z) r =
        (r:ℂ)^2 * f (r,z) := by
  let home := attachLeg D.src D.dst D.ext
  let P := fun (_ : Option (Fin D.nodes)) => trace
  obtain ⟨F,h,hj⟩ := maxwell_graphs T D.route D.left D.right d hL (half_pos hL) P home D.valence
  obtain ⟨f,hf⟩ := soft_joint T D.route D.left D.right he hu hv hL
    (endpoint_bound d hL (half_pos hL) P home _ h (fun _ => 0))
    (fixed_limit d hL (half_pos hL) P home _ h (fun _ => rfl) (fun _ => 0))
    (no_bridges _ _ D.proper) (routing_joint he D u v)
  refine ⟨f, fun r z => ?_⟩
  exact ((hj (beam (e z) (u z) (v z) r) (fun _ => 0)
    (routing D (e z) (u z) (v z) r)).2.2).trans (hf r z)

theorem matrix_joint {e : Z → Direction} {p : Z → Fin 3 → Direction}
    (he : Continuous e) (hp : ∀ i,Continuous (fun z => p z i)) :
    ∃ F : ℕ → Response Z, ∀ n i j r z,
      sumGraphs T hL (e z) (p z) N G c n i j r = (r:ℂ)^2 * F n i j (r,z) := by
  have h (n : ℕ) (i j : Fin 3) (l : Fin (N n)) :=
    proper_joint T hL (G n l) he (hp i) (hp j)
  choose f hf using h
  refine ⟨fun n i j => ⟨fun x => ∑ l,c n i j l * f n i j l x,
    continuous_finset_sum _ (fun l _ => continuous_const.mul (f n i j l).continuous)⟩,
      fun n i j r z => ?_⟩
  change _ = (r:ℂ)^2 * (∑ l,c n i j l * f n i j l (r,z))
  rw [sumGraphs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [hf]
  ring

end UV.PairPlane.Diagonal.Screen
