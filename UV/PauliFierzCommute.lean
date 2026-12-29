import UV.PauliFierzColumn

/-! The semigroup preserves the physical domain and commutes there with the self-adjoint generator. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A) (u:X)

include a
theorem heat_commute (t:ℝ):A (heat A t u)=heat A t (A u):=by
  rw [←col_apply a]
  have k:=cfc_mul (id:ℝ→ℝ) (ht t) A continuous_id.continuousOn (ht_cont t).continuousOn
  rw [cfc_id ℝ A a] at k
  rw [show col t=(fun q=>id q*ht t q) from funext fun _=>mul_comm ..,k,mul_apply]
  rfl

theorem transfer_swap (y:X) (t:ℝ):
    ⟪heat A t u,A y⟫=⟪heat A t (A u),y⟫:=by
  rw [←swap a,heat_commute a]

end UV.PauliFierz.Spectral
