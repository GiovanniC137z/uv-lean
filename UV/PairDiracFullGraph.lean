import UV.PairDiracPhysical
import UV.PairDiracResponse

/-! Rooted joint absolute convergence and soft behavior for the actual
closed coefficients. The mixed result admits the prescribed infrared
regularization of open charged states only in the photon factor. -/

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
  (home : Leg E X → V) (s : V → Bool)

def Rooted (D : OSFourSpace → ℝ) :=
  ∃ F : Model E X V s, realizesAll d hL hm P home s F ∧
    ∀ x p β,Integrable (density T R a b L (fixedEnds s F p) (s ∘ home) D x β)
        ((freeMeasure R).prod (chargedMeasure s)) ∧
      Integrable (physical T R a b d hL hm P home s D x p β) (freeMeasure R) ∧
      (∫ z,physical T R a b d hL hm P home s D x p β z ∂freeMeasure R)=
        ∫ w,density T R a b L (fixedEnds s F p) (s ∘ home) D x β w
          ∂(freeMeasure R).prod (chargedMeasure s)

theorem mixed_graphs (hn : ∀ v,enough (s v) (labels home v))
    {D : OSFourSpace → ℝ} {C : ℝ} (hD : IRBound D C) :
    Rooted T R a b d hL hm P home s D := by
  obtain ⟨F,h⟩ := completion d hL hm P home s hn
  refine ⟨F,h,fun x p β => ?_⟩
  have hi := open_graph T R a b hL (endpoint_bound d hL hm P home s h p) (s ∘ home) hD x β
  exact ⟨hi,assemble_int T R a b d hL hm P home s h D x p β hi⟩

theorem maxwell_graphs (hn : ∀ v,2≤(labels home v).card) :
    Rooted T R a b d hL hm P home (fun _ => true) maxwell := by
  obtain ⟨F,h⟩ := completion d hL hm P home (fun _ => true) hn
  refine ⟨F,h,fun x p β => ?_⟩
  have hi := closed_graph T R a b hL (endpoint_bound d hL hm P home _ h p) x β
  exact ⟨hi,assemble_int T R a b d hL hm P home _ h maxwell x p β hi⟩

theorem proper_graphs (home : Leg E Bool → V) (hn : ∀ v,2≤(labels home v).card)
    (e u v : Direction) (p : V → Momentum) {β : ℝ → Fin n → OSFourSpace}
    (hg : ProperGraph A) (hb : Continuous β) :
    Quadratic (fun r => ∫ z,physical T R a b d hL hm P home (fun _ => true) maxwell
      (beam e u v r) p (β r) z ∂freeMeasure R) := by
  obtain ⟨F,h,hj⟩ := maxwell_graphs T R a b d hL hm P home hn
  have he (r : ℝ) := (hj (beam e u v r) p (β r)).2.2
  simp_rw [he]
  exact soft_limit T R a b e u v hL (endpoint_bound d hL hm P home _ h p)
    (fixed_limit d hL hm P home _ h (fun _ => rfl) p) hg hb

end UV.PairPlane.Diagonal
