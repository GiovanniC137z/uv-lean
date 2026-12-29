import UV.OpticalEndpointFormEliminate

/-! A limiting ground vector satisfies the weak eigenvalue equation on all test columns. A channel orthogonal to a minimizing sequence therefore has zero limiting cross term. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ} {μ:ℝ}
variable [CompleteSpace X] (c:Closed ι q) (a:Trial ι q) (f:Bottom ι q μ)

include a f
theorem orth_test {y:c.Y} (m:Minimal c μ y) {x:ℕ→D}
    (w:Tendsto (fun i=>c.z (x i)) atTop (𝓝 y)) (v:D)
    (o:∀ i,⟪ι v,ι (x i)⟫=0):Tendsto (fun i=>q v (x i)) atTop (𝓝 0):=by
  have e:⟪ι v,c.j y⟫=0:=tendsto_nhds_unique
    (tendsto_const_nhds.inner ((c.j.continuous.tendsto _).comp w))
    (tendsto_const_nhds.congr' (.of_forall fun i=>by simp only [Function.comp_apply,c.test,o]))
  have p:⟪c.z v,y⟫=0:=by
    rw [extremal c a f m,ContinuousLinearMap.adjoint_inner_right,c.test,inner_smul_right,e,mul_zero]
  have t:Tendsto (fun i=>⟪c.z v,c.z (x i)⟫) atTop (𝓝 ⟪c.z v,y⟫):=tendsto_const_nhds.inner w
  simpa only [c.law,p] using t

omit [CompleteSpace X] a f in
theorem tight_seq (s:Tight c μ) {x:ℕ→D} (u:∀ i,‖ι (x i)‖=1)
    (t:Tendsto (fun i=>(q (x i) (x i)).re) atTop (𝓝 μ)):
    ∃ l:ℕ→ℕ,StrictMono l ∧ ∃ y:c.Y,Tendsto (fun i=>c.z (x (l i))) atTop (𝓝 y) ∧
      Minimal c μ y:=by
  simp_rw [←c.square] at t
  obtain ⟨l,h,y,a⟩:=s x t (by simp_rw [u];exact tendsto_const_nhds)
  have m:=((c.j.continuous.tendsto y).comp a).norm
  simp only [Function.comp_apply,c.test,u] at m
  have e:=tendsto_nhds_unique m tendsto_const_nhds
  refine ⟨l,h,y,a,?_⟩
  rw [Minimal,e,one_pow,mul_one]
  exact tendsto_nhds_unique (a.norm.pow 2) (t.comp h.tendsto_atTop)

end Lowest

end UV.WilsonForm
