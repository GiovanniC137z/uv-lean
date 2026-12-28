import UV.PairDiracFullGraph
import UV.PairDiracConservation
import UV.PairDiracDeletion
import UV.PairDiracSector

/-! Specialize to the same K−1 dimensional ball for the transverse
and paired normal records, and m=1/L. A proper graph is described
only by its labelled incidences, connectivity, valence and unit
polarization components. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {d : ℕ} (T : Momentum →ₗᵢ[ℝ] Y d) {L : ℝ} (hL : 0<L)

theorem common_readout (L : ℝ) (q : Momentum) :
    edge T L q=b d L (‖q‖^2) := by
  have he : ‖L • T q‖=‖PairPlane.ray d L (‖q‖^2)‖ := by
    rw [norm_smul,T.norm_map,PairPlane.ray,norm_smul,(axis d).property,mul_one,norm_mul,
      Real.sqrt_sq (norm_nonneg _),Real.norm_of_nonneg (norm_nonneg _)]
  rw [edge,b,normal_shell_characteristic_radial he]

def halfMass (L : ℝ) := L⁻¹/2
theorem half_pos (hL : 0<L) : 0<halfMass L := by unfold halfMass;positivity
theorem physical_mass (L : ℝ) : 2*halfMass L=L⁻¹ := by unfold halfMass;ring

structure Diagram where
  edges : ℕ
  nodes : ℕ
  src : Fin edges → Option (Fin nodes)
  dst : Fin edges → Option (Fin nodes)
  ext : Bool → Option (Fin nodes)
  route : WilsonIncidenceBasis (groundedNetworkIncidence src dst).row
  proper : ∀ e,connectedAfter src dst e
  valence : ∀ v,2≤(labels (attachLeg src dst ext) v).card
  left : Fin edges → Direction
  right : Fin edges → Direction

def routing (G : Diagram) (e u v : Direction) (r : ℝ) :=
  loads G.ext (beam e u v r) (fun _ => 0)

theorem beam_balance (G : Diagram) (e u v : Direction) (r : ℝ) (z : Chords G.route)
    (w : Option (Fin G.nodes)) :
    incoming G.src G.dst G.ext G.left G.right (beam e u v r)
      (G.route.flow (routing G e u v r) z) w=0 := by
  apply all_balances G.src G.dst G.ext G.route G.left G.right (beam e u v r) (fun _ => 0)
  rw [Finset.sum_const_zero,Fintype.sum_bool,(beam_momenta e u v r).1,
    (beam_momenta e u v r).2.1,neg_add_cancel]

theorem routing_cont (G : Diagram) (e u v : Direction) : Continuous (routing G e u v) := by
  apply continuous_pi
  intro j
  unfold routing loads imbalance
  refine continuous_const.sub (continuous_finset_sum _ (fun i _ => ?_))
  by_cases h : G.ext i=some j
  · simp only [if_pos h]
    change Continuous (fun r : ℝ => r • (if i then opposite e else e).val)
    exact continuous_id.smul continuous_const
  · simp only [if_neg h]
    exact continuous_const

def contribution (G : Diagram) (e u v : Direction) (r : ℝ) :=
  ∫ z, physical T G.route G.left G.right d hL (half_pos hL) (fun _ => trace)
    (attachLeg G.src G.dst G.ext) (fun _ => true) maxwell (beam e u v r)
    (fun _ => 0) (routing G e u v r) z ∂freeMeasure G.route

theorem proper_coefficient (G : Diagram) (e u v : Direction) :
    Quadratic (contribution T hL G e u v) :=
  proper_graphs T G.route G.left G.right d hL (half_pos hL) (fun _ => trace)
    (attachLeg G.src G.dst G.ext) G.valence e u v (fun _ => 0)
    (no_bridges _ _ G.proper) (routing_cont G e u v)

end UV.PairPlane.Diagonal
