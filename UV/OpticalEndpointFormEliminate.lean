import UV.OpticalEndpointFormBlockLimit

/-! Eliminating an energetically separated projection of a ground vector. Cross terms tending to zero in the form norm are allowed. -/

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

include a
omit [CompleteSpace X] in
theorem near (v:c.Y):
    ∃ x:ℕ→D,Tendsto (fun i=>c.z (x i)) atTop (𝓝 v) ∧
      Tendsto (fun i=>ι (x i)) atTop (𝓝 (c.j v)):=by
  obtain ⟨x,u,w⟩:=approximate c a (fun _=>v)
  exact ⟨x,tendsto_of_tendsto_of_dist tendsto_const_nhds u,
    tendsto_of_tendsto_of_dist tendsto_const_nhds w⟩

include f in
theorem eliminate {y v:c.Y} (m:Minimal c μ y) {x z u:ℕ→D} {σ:ℝ} (g:μ<σ)
    (w:Tendsto (fun i=>c.z (x i)) atTop (𝓝 y))
    (b:Tendsto (fun i=>c.z (z i)) atTop (𝓝 v))
    (t:Tendsto (fun i=>c.z (u i)) atTop (𝓝 0))
    (k:∀ i,⟪ι (z i),ι (x i)⟫=⟪ι (z i),ι (z i)⟫)
    (l:∀ i,σ*‖ι (z i)‖^2≤(q (z i) (x i)).re-(q (z i) (u i)).re):
    v=0:=by
  have j:=(c.j.continuous.tendsto v).comp b
  have h:=(c.j.continuous.tendsto y).comp w
  have e:⟪c.j v,c.j y⟫=⟪c.j v,c.j v⟫:=
    tendsto_nhds_unique (j.inner h) ((j.inner j).congr' (.of_forall fun i=>by
      simp only [Function.comp_apply,c.test];exact (k i).symm))
  have r:σ*‖c.j v‖^2≤⟪v,y⟫.re-⟪v,(0:c.Y)⟫.re:=by
    refine le_of_tendsto_of_tendsto ((j.norm.pow 2).const_mul σ)
      (((Complex.continuous_re.tendsto _).comp (b.inner w)).sub ((Complex.continuous_re.tendsto _).comp (b.inner t))) (.of_forall fun i=>?_)
    simp only [Function.comp_apply,c.test,c.law]
    exact l i
  have p:⟪v,y⟫=(μ:ℂ)*⟪c.j v,c.j v⟫:=by
    rw [extremal c a f m]
    rw [ContinuousLinearMap.adjoint_inner_right,inner_smul_right,e]
  rw [p,inner_zero_right,Complex.zero_re,sub_zero,Complex.re_ofReal_mul] at r
  apply c.one a
  rw [map_zero]
  by_contra n
  have i:⟪c.j v,c.j v⟫.re=‖c.j v‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  rw [i] at r
  exact (mul_lt_mul_of_pos_right g (sq_pos_of_pos (norm_pos_iff.mpr n))).not_ge r

end Lowest

end UV.WilsonForm
