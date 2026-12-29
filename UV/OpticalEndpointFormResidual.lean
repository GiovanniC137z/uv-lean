import UV.OpticalEndpointFormBend
import UV.OpticalEndpointFormCommutator

/-! An eigenvector in the graph can be tested against the square of a bounded multiplier by approximation in the completed form norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S} {n b:Form V} {d:Chart} {s:ℝ}
variable (p:Regular π₀ n) (h:Relative (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s)
  (c:Closed (d.lift π₀) (shifted (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s))

abbrev Yform (d:Chart) (π₀:V→ₗ[ℂ] S) (n b:Form V) (s:ℝ):=
  shifted (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s

def error (c:Closed (d.lift π₀) (Yform d π₀ n b s)) (E:ℝ) (x t:C V):=
  ⟪c.z x,c.z t⟫.re-(E+s)*⟪d.lift π₀ x,d.lift π₀ t⟫.re
variable (y:c.Y) (E:ℝ)
theorem err_eq (v:∀ t:c.Y,⟪t,y⟫=⟪c.j t,E • c.j y+s • c.j y⟫) (x t:C V):
    error c E x t=⟪c.z x-y,c.z t⟫.re-
      (E+s)*⟪c.j (c.z x-y),d.lift π₀ t⟫.re:=by
  have a:⟪y,c.z t⟫.re=(E+s)*⟪c.j y,d.lift π₀ t⟫.re:=by
    rw [←inner_conj_symm,Complex.conj_re,v,c.test,inner_add_right,←Complex.coe_smul,
      ←Complex.coe_smul,inner_smul_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,←inner_conj_symm (c.j y),Complex.conj_re,add_mul]
  rw [error,inner_sub_left,Complex.sub_re,a,map_sub,c.test,inner_sub_left,Complex.sub_re]
  ring

include p h
theorem weight_estimate (W:Weight) (x:C V):
    ‖c.z (W.applyTo x)‖≤(√(10+2*s)*W.D)*‖c.z x‖:=by
  have a:=h.1
  have z:=W.nn
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,mul_pow,sq_sqrt (by linarith)]
  exact W.graph_bound p h c x

theorem err_zero (W:Weight)
    (v:∀ t:c.Y,⟪t,y⟫=⟪c.j t,E • c.j y+s • c.j y⟫) {u:ℕ→C V}
    (a:Tendsto (fun i=>c.z (u i)) atTop (𝓝 y)):
    Tendsto (fun i=>error c E (u i) (W.applyTo (W.applyTo (u i)))) atTop (𝓝 0):=by
  let A:=√(10+2*s)*W.D
  have z:=W.nn
  have m:0≤A:=by unfold A;positivity
  have f (x:C V):‖c.z (W.applyTo (W.applyTo x))‖≤A*(A*‖c.z x‖):=
    (weight_estimate p h c W _).trans (mul_le_mul_of_nonneg_left (weight_estimate p h c W _) m)
  have q:=a.sub (tendsto_const_nhds (x:=y))
  rw [sub_self] at q
  have g:=((q.norm.add ((c.j.continuous.tendsto 0 |>.comp q).norm.const_mul |E+s|))).mul
    ((a.norm.const_mul A).const_mul A)
  simp only [Function.comp_apply,map_zero,norm_zero,mul_zero,add_zero,zero_mul] at g
  apply squeeze_zero_norm _ g
  intro i
  let x:=u i
  let t:=W.applyTo (W.applyTo x)
  have b:‖d.lift π₀ t‖≤A*(A*‖c.z x‖):=by
    rw [←c.test]
    have o:‖c.j (c.z t)‖≤‖c.z t‖:=by
      rw [c.test,←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),c.square]
      have k:0≤(d.potential n t t).re:=by
        rw [d.potential_re p.fibre]
        exact integral_nonneg_of_ae (radial_ae.mono fun _ l=>mul_nonneg (d.pos l).le (p.2.2.2 _ l _))
      apply le_trans _ (principal_lower h t)
      rw [Chart.diagonal,Complex.add_re]
      linarith [d.kinetic_pos π₀ t]
    exact o.trans (f _)
  rw [Real.norm_eq_abs,err_eq c y E v,add_mul ‖c.z (u i)-y‖]
  apply (abs_sub ..).trans
  rw [abs_mul]
  refine add_le_add ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)) ?_
  · exact mul_le_mul_of_nonneg_left (f x) (norm_nonneg _)
  rw [mul_assoc |E+s|]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _)))) (abs_nonneg _)

end Decay

end UV.WilsonForm
