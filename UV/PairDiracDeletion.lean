import UV.PairDiracRoute

/-! Pass directly from graph connectivity after each edge deletion to
regularity almost everywhere in the chord momenta. Parallel edges
and loops remain separate incidence labels. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] {n : ℕ} (src dst : E → Option (Fin n))

def connectedAfter (e : E) :=
  ∃ G' : SimpleGraph (Option (Fin n)),G'.Connected ∧
    NetworkOrientationCovers G' (fun j : {j : E // j≠e} => src j) (fun j => dst j)

theorem no_bridges [DecidableEq E] (h : ∀ e,connectedAfter src dst e) :
    ProperGraph (groundedNetworkIncidence src dst).row := by
  intro e
  obtain ⟨G',hc,ho⟩ := h e
  exact wilson_incidence_nonbridge src dst e G' hc ho

theorem ir_exact {r : ℝ} {q : OSFourSpace} (hq : r≤‖q‖) : cap r q=(‖q‖^2)⁻¹ := by
  rw [cap,max_eq_right hq]

end UV.PairPlane.Diagonal
