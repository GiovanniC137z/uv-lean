import UV.OpticalEndpointFormBlocks

/-! A projection reducing the principal form preserves the full perturbed form domain. Its action on a Hilbert vector is identified by testing all core columns. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ} {μ:ℝ}

variable {b:D→D→ℂ} {t:ℝ}
  (c:Closed ι (shifted ι q b t)) (a:Trial ι (shifted ι q b t))
  (p:Principal ι q) (r:Relative ι q b t) (T:D→ₗ[ℂ] D)
  (i:∀ x,T (T x)=T x) (g:Preserves T (fun x y=>⟪ι x,ι y⟫)) (k:Preserves T q)

include i
theorem contract {v:D→D→ℂ} (s:Pairing v) (u:∀ x,0≤(v x x).re)
    (m:Preserves T v) (x:D):(v (T x) (T x)).re≤(v x x).re:=by
  have h:=u (x-T x)
  have e:=m x (T x)
  rw [i] at e
  rw [s.expand,←e] at h
  linarith

include g k r p
theorem bounded_project (x:D):‖c.z (T x)‖^2≤(4+2*t)*‖c.z x‖^2:=by
  have u:=contract T i (Pairing.pull ι)
    (fun _=>inner_self_nonneg (𝕜:=ℂ)) g x
  have z:‖ι (T x)‖^2≤‖ι x‖^2:=by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ)];exact u
  have y:=principal_lower r x
  have w:=mul_le_mul_of_nonneg_left (z.trans
    ((le_add_of_nonneg_right (div_nonneg (p.nn x) zero_le_two)).trans y)) (zero_le_one.trans r.1)
  rw [c.square,c.square]
  linarith only [w,contract T i p.toPairing p.nn k x,y,relative_control p r (T x),sq_nonneg ‖ι x‖]

theorem project_limit {x:ℕ→D} {y:c.Y} (h:Tendsto (fun m=>c.z (x m)) atTop (𝓝 y)):
    ∃ w:c.Y,Tendsto (fun m=>c.z (T (x m))) atTop (𝓝 w) ∧
       ∀ z,⟪ι z,c.j w⟫=⟪ι (T z),c.j y⟫:=by
  have e:=h.cauchySeq
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at e
  have o:=((e.pow 2).const_mul (4+2*t)).sqrt
  simp only [zero_pow (show (2:ℕ)≠0 by decide),mul_zero,sqrt_zero] at o
  have d:CauchySeq (fun m=>c.z (T (x m))):=by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    apply squeeze_zero (fun _=>dist_nonneg) _ o
    intro j
    rw [dist_eq_norm,dist_eq_norm,←map_sub,←map_sub,←map_sub]
    exact le_sqrt_of_sq_le (bounded_project c p r T i g k _)
  obtain ⟨w,b⟩:=cauchySeq_tendsto_of_complete d
  refine ⟨w,b,fun z=>?_⟩
  have m:=(c.j.continuous.tendsto w).comp b
  have n:=(c.j.continuous.tendsto y).comp h
  exact tendsto_nhds_unique (tendsto_const_nhds.inner m)
    ((tendsto_const_nhds.inner n).congr' (.of_forall fun l=>by
      simp only [Function.comp_apply,c.test];exact g z (x l)))

end Lowest

end UV.WilsonForm
