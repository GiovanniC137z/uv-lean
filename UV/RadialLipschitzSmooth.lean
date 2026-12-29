import UV.RadialLipschitzCore

/-! The smooth multiplier acts on the closed form. For an eigenvector the exact localized identity passes from the core without imposing differentiability on the vector itself. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S} {n b:Form V} {d:Chart} {s:ℝ}
variable (p:Regular π₀ n) (q:Fibre b)
  (h:Relative (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s)
  (c:Closed (d.lift π₀) (Yform d π₀ n b s))

variable (W:Weight)

theorem minus (x y:C V):W.applyTo (x-y)=W.applyTo x-W.applyTo y:=by
  apply Subtype.ext
  funext r
  exact smul_sub (W.w r:ℂ) (x.val r) (y.val r)

include p h in
theorem lifted {x:ℕ→C V} {y:c.Y} (t:Tendsto (fun i=>c.z (x i)) atTop (𝓝 y)):
    ∃ z:c.Y,Tendsto (fun i=>c.z (W.applyTo (x i))) atTop (𝓝 z) ∧ c.j z=(bounded W).act (c.j y):=by
  have r:=t.cauchySeq
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at r
  have u:=r.const_mul (√(10+2*s)*W.D)
  rw [mul_zero] at u
  have a:CauchySeq (fun i=>c.z (W.applyTo (x i))):=by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _=>dist_nonneg) (fun i=>?_) u
    rw [dist_eq_norm,dist_eq_norm,←map_sub,←map_sub,←minus]
    exact weight_estimate p h c W _
  obtain ⟨z,b⟩:=cauchySeq_tendsto_of_complete a
  have m:=((bounded W).continuous.tendsto (c.j y)).comp ((c.j.continuous.tendsto y).comp t)
  exact ⟨z,b,tendsto_nhds_unique ((c.j.continuous.tendsto z).comp b)
    (m.congr' (.of_forall fun _=>(action_core c W _).symm))⟩

variable [CompleteSpace S]

include p h q in
theorem smooth {u:Chart.Space S} {E:ℝ} (eig:c.graph s u (E • u)):
    ∃ z:c.Y,c.j z=(bounded W).act u ∧
      ‖z‖^2=(E+s)*‖c.j z‖^2+‖(bounded_deriv W).act u‖^2:=by
  obtain ⟨y,rfl,v⟩:=(c.graph_eq s _ _).mp eig
  obtain ⟨t,ht,j⟩:=mem_closure_iff_seq_limit.mp (c.dense y)
  choose x k using ht
  have m:Tendsto (fun i=>c.z (x i)) atTop (𝓝 y):=by simp_rw [k];exact j
  obtain ⟨z,dz,g⟩:=lifted p h c W m
  refine ⟨z,g,?_⟩
  have jz:=((c.j.continuous.tendsto z).comp dz).norm
  have a:=((bounded_deriv W).continuous.tendsto (c.j y)).comp ((c.j.continuous.tendsto y).comp m)
  have l:=((err_zero p h c y E W v m).add ((jz.pow 2).const_mul (E+s))).add (a.norm.pow 2)
  rw [zero_add] at l
  apply tendsto_nhds_unique (dz.norm.pow 2)
  refine l.congr' (.of_forall fun i=>?_)
  simp only [Function.comp_apply,c.test,Bound.size]
  exact (core_identity p q c W E _).symm


end UV.WilsonForm.Decay.Localization
