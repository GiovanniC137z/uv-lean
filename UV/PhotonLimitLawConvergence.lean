import UV.PhotonLimitCage

/-! Weak convergence as random distributions. All bounded weakly continuous observations are measurable and converge in expectation. No general infinite-dimensional continuity theorem is postulated. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]
variable [IsTopologicalAddGroup F]
namespace State
variable {D:Law} {R:State D F} {p:Gauge F} {B:ℝ}


def Weak {A:ℕ→Law} (Y:∀ n,State (A n) F) (Z:State D F):Prop:=
  ∀ g:Observation F, Measurable (fun ω=>g (Z.z ω)) ∧
    (∀ n,Measurable (fun ω=>g ((Y n).z ω))) ∧
    Tendsto (fun n=>(Y n).observe g) atTop (𝓝 (Z.observe g))

theorem weak {A:ℕ→Law} {Y:∀ n,State (A n) F}
    (r:∀ n,(Y n).Controlled p B) (h:R.Controlled p B)
    (c:Approaches Y R):Weak Y R:=by
  intro g
  refine ⟨observes h g,fun n=>observes (r n) g,approximate fun ε e=>?_⟩
  let M:=2*‖g‖*|B|/ε+1
  have m:0<M:=by unfold M;positivity
  have u:(2*‖g‖/M)*B≤ε:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ m]
    have t:ε*M=2*‖g‖*|B|+ε:=by unfold M;field_simp
    rw [t]
    exact (mul_le_mul_of_nonneg_left (le_abs_self B) (by positivity : 0≤2*‖g‖)).trans
      (le_add_of_nonneg_right e.le)
  obtain ⟨a,l,x⟩:=p.extension M g
  exact ⟨_,_,real_limit c a,fun n=>(observation_error (r n) g M m a l x).trans u,
    (observation_error h g M m a l x).trans u⟩
end State

end Testing
end UV.PhotonLimit
