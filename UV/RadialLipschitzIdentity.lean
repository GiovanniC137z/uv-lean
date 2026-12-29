import UV.RadialLipschitzClosed
import UV.RadialLipschitzDensity

/-! The full Lipschitz localization identity in the physical radial measure, with both the closure shift and the eigenvalue subtracted. It is valid for every eigenvector of the same form. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S} {n b:Form V} {d:Chart} {s:ℝ}
variable (p:Regular π₀ n) (q:Fibre b)
  (h:Relative (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s)
  (c:Closed (d.lift π₀) (Yform d π₀ n b s))

variable [CompleteSpace S] {u:Chart.Space S} {E:ℝ} {K:ℝ≥0} {w:ℝ→ℝ}

def identityAt (u:Chart.Space S) (E:ℝ) (w:ℝ→ℝ):Prop:=
  (∀ᵐ r ∂dr,DifferentiableAt ℝ w r) ∧
  Integrable (cost d u w) dr ∧
  ∃! z:c.Y,(∀ᵐ r ∂dr,c.j z r=w r • u r) ∧
    (∀ᵐ r ∂dr,radial d (c.j z) r=w r • radial d u r) ∧
    ⟪z,z⟫-(s:ℂ)*⟪c.j z,c.j z⟫-(E:ℂ)*⟪c.j z,c.j z⟫=(↑(∫ r,cost d u w r ∂dr):ℂ)

theorem pure_diagonal {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (z:X):
    ⟪z,z⟫=(↑(‖z‖^2):ℂ):=
  (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) z).trans (Complex.ofReal_pow ..).symm

omit [CompleteSpace S] in
theorem diagonal_cost (z:c.Y) (E:ℝ) :
    ⟪z,z⟫-(s:ℂ)*⟪c.j z,c.j z⟫-(E:ℂ)*⟪c.j z,c.j z⟫=
      (↑(‖z‖^2-(s+E)*‖c.j z‖^2):ℂ):=by
  rw [pure_diagonal,pure_diagonal]
  push_cast
  ring

include p q h in
theorem lipschitz (tr:Trial (d.lift π₀) (Yform d π₀ n b s))
    (eig:c.graph s u (E • u)) (l:LipschitzOnWith K w interval):
    identityAt c u E w:=by
  obtain ⟨t⟩:=approximate l
  obtain ⟨z,g,r⟩:=completed p q h c tr eig t
  have m:∀ᵐ r ∂dr,c.j z r=w r • u r:=g.symm ▸ t.limit.rep u
  obtain ⟨i,f⟩:=density d u t.gradient
  refine ⟨diff_ae l,i,z,⟨m,?_,?_⟩,?_⟩
  · filter_upwards [m] with x hx
    rw [radial,radial,hx,smul_comm]
  · rw [←f,diagonal_cost,r]
    congr 1
    ring
  rintro y ⟨a,-⟩
  apply c.one tr
  apply Lp.ext
  filter_upwards [a,m] with r h₁ h₂
  exact h₁.trans h₂.symm

end UV.WilsonForm.Decay.Localization
