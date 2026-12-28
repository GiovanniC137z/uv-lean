import UV.PairDiracTwoPoint
import UV.PairDiracPackets
import UV.PairDiracTadpole

/-! For any finite contractions at each positive order, form the
three-by-three transverse response along one fixed unit direction.
Its inverse after dividing out the tree Maxwell square has a finite
residue in each coefficient, and the tree residue is one. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {d : ℕ} (T : Momentum →ₗᵢ[ℝ] Y d) {L : ℝ} (hL : 0<L)
    (e : Direction) (axes : Fin 3 → Direction) (N : ℕ → ℕ)
    (G : ∀ n,Fin (N n) → Diagram) (c : ∀ n,Fin 3 → Fin 3 → Fin (N n) → ℂ)

def sumGraphs (n : ℕ) (i j : Fin 3) (r : ℝ) :=
  ∑ l,c n i j l * contribution T hL (G n l) e (axes i) (axes j) r

theorem photon_pole :
    ∃ J : ℕ → Transverse,
      (∀ n i j r,sumGraphs T hL e axes N G c n i j r=(r:ℂ)^2*(J n i j).val r) ∧
      treeSeries J*inverseSeries J=1 ∧ inverseSeries J*treeSeries J=1 ∧
      (∀ i,(diagonalResidue J 0 i i).val 0=1) ∧
      ∀ n i j,Tendsto (fun r : ℝ => (r:ℂ)^2*transversePole J n i j r)
        (𝓝[>] 0) (𝓝 ((diagonalResidue J n i j).val 0)) := by
  refine massless _ (fun n i j => ?_)
  exact quadratic_sum (c n i j) (f:=fun l => contribution T hL (G n l) e (axes i) (axes j))
    (fun l => proper_coefficient T hL (G n l) e (axes i) (axes j))

end UV.PairPlane.Diagonal
