import UV.PairDiracComposition
import UV.PairDiracFullGraph

/-! Joint absolute convergence with a pair of tests per open chain.
No new independent charged circulation is assigned to that chain.
The test norm is uniform in its total momentum transfer. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {E X V δ : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype δ] {n : ℕ} {A : E → Fin n → ℝ}
  (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) (R : WilsonIncidenceBasis A)
  (a b : E → Direction) {L m : ℝ}
  (d : ℕ) (hL : 0<L) (hm : 0<m) (P : V → Spin →L[ℂ] ℂ)
  (home : Leg E X → V) (s : V → Bool) (f g : V → Momentum → ℂ)

def tests := assemble (fun v => testFactor (labels home v) (f v) (g v) (s v))

abbrev testMeasures := Measure.pi (fun v => testMeasure (s v))

theorem packets (hn : ∀ v,enough (s v) (labels home v))
    (ht : ∀ v,s v=false → PacketTest (f v) ∧ PacketTest (g v))
    {D : OSFourSpace → ℝ} {C : ℝ} (hD : IRBound D C) :
    ∃ F,realizesAll d hL hm P home s F ∧
      ∀ x β,Integrable (density T R a b L (compose (tests home s f g) F)
        (s ∘ home) D x β) ((freeMeasure R).prod ((testMeasures s).prod (chargedMeasure s))) := by
  obtain ⟨F,h⟩ := completion d hL hm P home s hn
  have hb : Bound (testMeasures s) (tests home s f g) :=
    vertex_bound (fun v => each_test (labels home v) (f v) (g v) (s v) (ht v))
  exact ⟨F,h,open_graph T R a b hL (compose_bound hb h.1) _ hD⟩

end UV.PairPlane.Diagonal
