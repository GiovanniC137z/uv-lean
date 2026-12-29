import UV.PauliFierzWeak

/-! Strict sublevel witnesses expressed through a densely parametrized form domain. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

variable {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {ι:Type} (J:Y →L[ℂ] X) (A:X →L[ℂ] X) (d:ι→Y) (hd:DenseRange d)

include hd in
theorem variational (u:X) (c:ℝ) (h:A u=J (adjoint J u)):
    c<⟪u,A u⟫.re ↔ ∃ i,c<2*⟪u,J (d i)⟫.re-‖d i‖^2:=by
  rw [h,←adjoint_inner_left]
  change c<RCLike.re (⟪adjoint J u,adjoint J u⟫) ↔ _
  rw [inner_self_eq_norm_sq,score hd]
  simp only [adjoint_inner_left]

end UV.PauliFierz.Spectral
