import UV.OpticalEndpointFormCore

/-! Closability from comparison. A possible vertical vector in the completed graph is bounded by its distance to an arbitrary approximating test, so must vanish. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UniformSpace UniformSpace.Completion ContinuousLinearMap
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}


namespace Closed
variable (c:Closed ι q)
theorem square (x:D) : ‖c.z x‖^2=(q x x).re:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),c.law];rfl
variable (a:Trial ι q)
include a

theorem range_j:DenseRange c.j:=by
  intro w
  refine closure_mono ?_ (a.total w)
  rintro _ ⟨x,rfl⟩
  exact ⟨_,c.test x⟩

theorem contract (u:c.Y) : ‖c.j u‖≤‖u‖:=by
  refine c.dense.induction_on (p:=fun v=>‖c.j v‖≤‖v‖) u
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [c.test,←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),c.square]
  exact a.lower v

theorem one:Function.Injective c.j:=by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  obtain ⟨C,s⟩:=a.control
  have l:∀ w:c.Y,‖u‖^2≤C*‖u-w‖^2:=by
    intro w
    refine c.dense.induction_on (p:=fun y=>‖u‖^2≤C*‖u-y‖^2) w
      (isClosed_le continuous_const (by fun_prop)) ?_
    intro y
    obtain ⟨d,k⟩:=s y
    have m:‖u‖^2≤C*‖u-c.z y‖^2+d*‖c.j u‖:=by
      refine c.dense.induction_on (p:=fun x=>‖x‖^2≤C*‖x-c.z y‖^2+d*‖c.j x‖) u
        (isClosed_le (by fun_prop) (by fun_prop)) ?_
      intro x
      rw [←map_sub,c.square,c.square,c.test]
      exact k x
    rwa [h,norm_zero,mul_zero,add_zero] at m
  have d:=l u
  rw [sub_self,norm_zero,zero_pow (by decide:2≠0),mul_zero] at d
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm d (sq_nonneg _)))

end Closed

end UV.WilsonForm
