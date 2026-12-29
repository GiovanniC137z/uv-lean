import UV.HeatLinkScoreOperator
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A real line derivative is linear in the direction when all central differences satisfy a uniform quadratic estimate. This requires no multivariate differentiability assumption. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {F D : E → ℝ}
  (h : ∀ u, HasDerivAt (fun t : ℝ => F (t • u)) (D u) 0)

include h
theorem homogeneous (c : ℝ) (u : E) : D (c • u) = c * D u := by
  have p : HasDerivAt (fun t : ℝ => F (t • u)) (D u) ((fun t : ℝ => t*c) 0) :=
    by simpa using h u
  have r := p.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const c)
  simp only [Function.comp_def,mul_smul,one_mul] at r
  exact (h _).unique (by rw [mul_comm]; exact r)

theorem additive
    (p : ∀ w : E, ∃ C : ℝ, ∀ (z : E) (t : ℝ),
      F (z+t • w) + F (z-t • w) - 2*F z ≤ C*t^2)
    (u v : E) : D (u+v) = D u + D v := by
  let mid := (2:ℝ)⁻¹ • (u+v)
  let w := (2:ℝ)⁻¹ • (u-v)
  obtain ⟨C,hC⟩ := p w
  have r : IsLocalMax (fun t : ℝ => F (t • u)+F (t • v)-2*F (t • mid)-C*t^2) 0 := by
    apply Eventually.of_forall
    intro t
    have a := hC (t • mid) t
    rw [show t • mid+t • w = t • u by unfold mid w; module,
        show t • mid-t • w = t • v by unfold mid w; module] at a
    simp only [zero_smul,zero_pow (by decide : 2≠0),mul_zero]
    linarith only [a]
  have b := r.hasDerivAt_eq_zero ((((h u).add (h v)).sub ((h mid).const_mul 2)).sub
    (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul C))
  unfold mid at b
  rw [homogeneous h] at b
  norm_num at b
  linarith only [b]


end UV.HeatBulk.Score
