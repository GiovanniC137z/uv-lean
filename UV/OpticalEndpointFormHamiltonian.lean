import UV.OpticalEndpointFormOperator

/-! Self-adjointness is equality to the adjoint graph with a dense first projection. The lower bound is for the unshifted operator. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UniformSpace UniformSpace.Completion ContinuousLinearMap
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}

namespace Closed
open UV.PauliFierz.Spectral
variable (c:Closed ι q)


variable (s:ℝ)
theorem recover (v:X) : c.graph s (c.R v) (v-s • (c.R v)):=by
  rw [graph,sub_add_cancel]

theorem adjoint_graph (z w:X) :
    (∀ u y,c.graph s u y→⟪z,y⟫=⟪w,u⟫)↔c.graph s z w:=by
  rw [graph,←PauliFierz.Spectral.self_adjoint c.symmetric]
  constructor
  · intro h u y r
    rw [inner_add_left,←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal]
    have b:=h u (y-s • u) (by rw [graph,sub_add_cancel];exact r)
    rw [inner_sub_right,←Complex.coe_smul,inner_smul_right] at b
    exact sub_eq_iff_eq_add.mp b
  intro h u y r
  have b:=h u (y+s • u) r
  rw [inner_add_right,inner_add_left,←Complex.coe_smul,←Complex.coe_smul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal] at b
  exact add_right_cancel b

theorem pairing {z w:X} (h:c.graph s z w):
    ∃ u:c.Y,c.j u=z ∧ ⟪z,w⟫.re+s*‖z‖^2=‖u‖^2:=by
  obtain ⟨u,p,h⟩:=(c.graph_eq s z w).mp h
  refine ⟨u,p,?_⟩
  have b:=congrArg Complex.re (h u)
  rw [p,inner_add_right,←Complex.coe_smul,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul] at b
  rw [norm_sq_eq_re_inner (𝕜:=ℂ) u,norm_sq_eq_re_inner (𝕜:=ℂ) z]
  exact b.symm

def Hamiltonian : Prop :=
  Function.Injective c.j ∧ DenseRange c.j ∧
    Dense {z|∃ w,c.graph s z w} ∧
    (∀ z w w',c.graph s z w→c.graph s z w'→w=w') ∧
    (∀ z w,(∀ u y,c.graph s u y→⟪z,y⟫=⟪w,u⟫)↔c.graph s z w) ∧
    ∀ z w,c.graph s z w→(1-s)*‖z‖^2≤⟪z,w⟫.re

theorem hamiltonian (a:Trial ι q):c.Hamiltonian s:=by
  refine ⟨c.one a,c.range_j a,?_,?_,c.adjoint_graph s,?_⟩
  · refine (show Dense (Set.range c.R) from c.dense_R a).mono ?_
    rintro _ ⟨v,rfl⟩
    exact ⟨_,c.recover s v⟩
  · intro z w w' h k
    exact add_right_cancel (c.faithful_R a (show c.R (w+s • z)=c.R (w'+s • z) from
      Eq.trans h (Eq.symm k)))
  intro z w h
  obtain ⟨u,rfl,p⟩:=c.pairing s h
  linarith [pow_le_pow_left₀ (norm_nonneg _) (c.contract a u) 2]

end Closed

end UV.WilsonForm
