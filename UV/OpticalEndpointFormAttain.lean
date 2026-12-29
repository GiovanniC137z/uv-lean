import UV.OpticalEndpointFormTrap

/-! A normalized minimizing sequence has a full form limit. The compactness statement extends to arbitrary sequences in the completed domain. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ} {μ:ℝ}
variable (c:Closed ι q) (a:Trial ι q) (f:Bottom ι q μ)

theorem attain (s:Tight c μ) (b:Bottom ι q μ):
    ∃ y:c.Y, ‖c.j y‖=1 ∧ Minimal c μ y:=by
  obtain ⟨x,w,t⟩:=b.seq
  simp_rw [←c.square] at t
  obtain ⟨l,k,y,h⟩:=s x t (by simp_rw [w];exact tendsto_const_nhds)
  have n:= (c.j.continuous.tendsto y |>.comp h).norm
  simp only [Function.comp_apply,c.test,w] at n
  have e:=tendsto_nhds_unique n tendsto_const_nhds
  refine ⟨y,e,?_⟩
  rw [Minimal,e,one_pow,mul_one]
  exact tendsto_nhds_unique (h.norm.pow 2) (t.comp k.tendsto_atTop)

include a in
theorem approximate (y:ℕ→c.Y):
    ∃ x:ℕ→D,Tendsto (fun i=>dist (y i) (c.z (x i))) atTop (𝓝 0) ∧
       Tendsto (fun i=>dist (c.j (y i)) (ι (x i))) atTop (𝓝 0):=by
  choose x e using fun i=>c.dense.exists_dist_lt (y i)
      (show 0<1/((i:ℝ)+1) by positivity)
  have d:=squeeze_zero (fun i=>dist_nonneg (x:=y i) (y:=c.z (x i)))
    (fun i=>(e i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨x,d,squeeze_zero (fun _=>dist_nonneg) (fun i=>?_) d⟩
  rw [dist_eq_norm,dist_eq_norm,←c.test,←map_sub]
  exact c.contract a _

include a f in
theorem compact (s:Tight c μ) (y:ℕ→c.Y) (w:∀ i,‖c.j (y i)‖=1)
    (t:Tendsto (fun i=>‖y i‖^2) atTop (𝓝 μ)):
    ∃ k:ℕ→ℕ,StrictMono k ∧ ∃ v:c.Y,Tendsto (fun i=>y (k i)) atTop (𝓝 v) ∧
       ‖c.j v‖=1 ∧ Minimal c μ v:=by
  obtain ⟨x,h,h'⟩:=approximate c a y
  have u:=t.sqrt
  simp_rw [sqrt_sq (norm_nonneg _)] at u
  have n:Tendsto (fun i=>‖c.z (x i)‖) atTop (𝓝 (√μ)):=
    tendsto_of_tendsto_of_dist u (squeeze_zero (fun _=>dist_nonneg) (fun _=>by rw [dist_eq_norm (b:=c.z _)];exact dist_norm_norm_le ..) h)
  have m:Tendsto (fun i=>‖ι (x i)‖) atTop (𝓝 1):=
    tendsto_of_tendsto_of_dist (show Tendsto (fun i=>‖c.j (y i)‖) atTop (𝓝 1) by
      simp_rw [w];exact tendsto_const_nhds)
      (squeeze_zero (fun _=>dist_nonneg) (fun _=>by rw [dist_eq_norm (b:=ι _)];exact dist_norm_norm_le ..) h')
  have g:=n.pow 2
  rw [sq_sqrt (zero_le_one.trans (pos a f))] at g
  obtain ⟨k,l,v,j⟩:=s x g m
  have b:Tendsto (fun i=>y (k i)) atTop (𝓝 v):=
    tendsto_of_tendsto_of_dist j (by simp_rw [dist_comm];exact h.comp l.tendsto_atTop)
  have p:=(c.j.continuous.tendsto v |>.comp b).norm
  simp only [Function.comp_apply,w] at p
  have e:=tendsto_nhds_unique p tendsto_const_nhds
  refine ⟨k,l,v,b,e,?_⟩
  rw [Minimal,e,one_pow,mul_one]
  exact tendsto_nhds_unique (b.norm.pow 2) (t.comp l.tendsto_atTop)

end Lowest

end UV.WilsonForm
