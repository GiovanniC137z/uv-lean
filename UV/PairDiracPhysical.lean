import UV.PairDiracComplete
import UV.PairDiracSoft

/-! The physical graph is a product of complete integrated source
coefficients, multiplied by the Maxwell contractions and external
readouts. The rooted density recovers that product by integrating
just its auxiliary and charged variables, at every photon routing. -/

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

def physical (D : OSFourSpace → ℝ) (x : Data X) (p : V → Momentum)
    (β : Fin n → OSFourSpace) (z : Chords R) :=
  let q := R.flow β z
  probes T L x * ((∏ e,(D (q e):ℂ)*link T L (a e) (b e) (q e))*
    productValue d hL hm P home s (sockets a b x q) p)

abbrev Model (E X V : Type) (s : V → Bool) :=
  Data (Leg E X) × (V → Momentum) → Charges s → ℂ

def fixedEnds (F : Model E X V s) (p : V → Momentum) (y : Data (Leg E X)) := F (y,p)

variable {F : Model E X V s}
    (h : realizesAll d hL hm P home s F)

include h
theorem endpoint_bound (p : V → Momentum) :
    Bound (chargedMeasure s) (fixedEnds s F p) :=
  bound_pull h.1 (measurable_id.prodMk measurable_const)

theorem fixed_limit (hc : ∀ v,s v=true) (p : V → Momentum) :
    Limit (chargedMeasure s) (fixedEnds s F p) := by
  have ht := h.2.1 hc
  unfold Limit at ht
  exact ht.comp (show Continuous (fun x : Data (Leg E X) => (x,p)) by fun_prop)

theorem assemble_value (D : OSFourSpace → ℝ) (x : Data X) (p : V → Momentum)
    (β : Fin n → OSFourSpace) (z : Chords R) :
    physical T R a b d hL hm P home s D x p β z =
      ∫ y,density T R a b L (fixedEnds s F p) (s ∘ home) D x β (z,y) ∂chargedMeasure s := by
  simp only [physical,density,h.2.2,factors,Function.comp_apply,integral_const_mul,fixedEnds]
  ring

theorem assemble_int (D : OSFourSpace → ℝ) (x : Data X) (p : V → Momentum)
    (β : Fin n → OSFourSpace)
    (hi : Integrable (density T R a b L (fixedEnds s F p) (s ∘ home) D x β)
      ((freeMeasure R).prod (chargedMeasure s))) :
    Integrable (physical T R a b d hL hm P home s D x p β) (freeMeasure R) ∧
      (∫ z,physical T R a b d hL hm P home s D x p β z ∂freeMeasure R)=
        ∫ w,density T R a b L (fixedEnds s F p) (s ∘ home) D x β w
          ∂(freeMeasure R).prod (chargedMeasure s) := by
  have he := funext (assemble_value T R a b d hL hm P home s h D x p β)
  rw [he,integral_prod _ hi]
  exact ⟨hi.integral_prod_left,rfl⟩

end UV.PairPlane.Diagonal
