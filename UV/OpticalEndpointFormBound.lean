import UV.OpticalEndpointFormAbsorb

/-! Construction of the semibounded self-adjoint form sum. The shift is chosen after fixing the real coupling, with no smallness condition. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}

namespace Chart
variable (d:Chart)

variable {n b:Form V} {s A:ℝ}
theorem bound (p:Fibre n) (a:Fibre b) (k:LocalSmall π₀ n b s A):
    ∃ z:ℝ,Relative (d.lift π₀) (d.diagonal π₀ n) (d.potential b) z:=by
  have h:=d.hard_pos
  obtain ⟨D,l,m⟩:=d.radial_ineq p a k (show 0<1/2/d.hard by positivity)
  refine ⟨D+1,by linarith,fun x=>?_⟩
  have r:=m x
  rw [div_mul_cancel₀ _ h.ne'] at r
  rw [diagonal,Complex.add_re]
  linarith

variable [CompleteSpace S]
theorem form_sum (u:Function.Injective π₀) (v:DenseRange π₀) (p:Fibre n) (a:Fibre b)
    (j:Columns π₀ n) (l:∀ r∈interval,∀ z:V,0≤(n r z z).re) (k:LocalSmall π₀ n b s A):
    ∃ t:ℝ, Relative (d.lift π₀) (d.diagonal π₀ n) (d.potential b) t ∧
      ∃ c:Closed (d.lift π₀) (shifted (d.lift π₀) (d.diagonal π₀ n) (d.potential b) t),
        c.Hamiltonian t:=by
  obtain ⟨t,h⟩:=d.bound p a k
  have w:=perturb (d.principal u v p j l) h (d.potential_pair a)
  exact ⟨t,h,w.close,w.close.hamiltonian t w⟩

end Chart

end UV.WilsonForm
