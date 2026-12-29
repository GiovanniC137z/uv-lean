import UV.OpticalEndpointFormInjective

/-! The inverse of the shifted Hamiltonian and its variational characterization on the completed form space. -/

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


def R : X→L[ℂ] X:=PauliFierz.Spectral.inverse c.j
theorem positive : c.R.IsPositive:=inverse_pos c.j
theorem symmetric : IsSelfAdjoint c.R:=c.positive.isSelfAdjoint

def graph (s:ℝ) (u w:X) : Prop:=c.R (w+s • u)=u
theorem graph_eq (s:ℝ) (u w:X):
    c.graph s u w ↔ ∃ y:c.Y,c.j y=u ∧ ∀ v:c.Y,⟪v,y⟫=⟪c.j v,w+s • u⟫:=by
  constructor
  · exact fun h=>⟨adjoint c.j (w+s • u),h,fun v=>adjoint_inner_right ..⟩
  rintro ⟨y,rfl,h⟩
  have p:adjoint c.j (w+s • c.j y)=y:=by
    apply ext_inner_left ℂ
    intro v;rw [adjoint_inner_right,h]
  exact congrArg c.j p

variable (a:Trial ι q)
include a

theorem adjoint_dense :DenseRange (adjoint c.j):=by
  change Dense ((LinearMap.range (adjoint c.j).toLinearMap : Submodule ℂ c.Y) : Set c.Y)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y h
  apply c.one a
  rw [map_zero]
  apply ext_inner_left ℂ
  intro x
  rw [inner_zero_right,←adjoint_inner_left]
  exact (Submodule.mem_orthogonal _ y).mp h _ ⟨x,rfl⟩

theorem dense_R:DenseRange c.R:=
  (c.range_j a).comp (c.adjoint_dense a) c.j.continuous

theorem faithful_R : Function.Injective c.R:=injective c.symmetric (c.dense_R a)
theorem R_bound:‖c.R‖≤1:=by
  have b:‖c.j‖≤(√1)⁻¹:=by
    rw [sqrt_one,inv_one]
    exact opNorm_le_bound _ zero_le_one (fun x=>by rw [one_mul];exact c.contract a x)
  simpa only [inv_one] using inverse_norm c.j zero_lt_one b


end Closed

end UV.WilsonForm
