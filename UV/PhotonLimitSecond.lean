import UV.PhotonLimitWeyl
import UV.PhotonLimitMesh

/-! Second moments from bounded Weyl observables via a uniformly dominated sinc quotient. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Law
open SlabPhoton.Vacuum

def second (h:ℝ) (z:ℂ):=2*(1-z.re)/h^2

theorem formula {h:ℝ} (p:0<h) (x:ℝ):
    second h (character (h*x))=x^2*(sinc (h*x/2))^2:=by
  rw [second,character,Complex.exp_ofReal_mul_I_re]
  by_cases a:x=0
  · simp [a]
  rw [sinc_of_ne_zero (by exact div_ne_zero (mul_ne_zero p.ne' a) (by norm_num)),
    div_pow,Real.sin_sq_eq_half_sub,mul_div_cancel₀ _ (by norm_num)]
  field_simp

variable (D:Law) (X:D.H)
theorem second_weyl {h:ℝ} (p:0<h):
    second h (D.weyl (h • X))=∫ x,X x^2*(sinc (h*X x/2))^2 ∂D.μ:=by
  have u:(∫ a,(character ((h • X:D.H) a)).re ∂D.μ)=(D.weyl (h • X)).re:=
    integral_re (D.weyl_int _)
  rw [second,←u]
  have e:(1:ℝ)=∫ _ : D.Ω,(1:ℝ) ∂D.μ:=by simp
  rw [e,←integral_sub (integrable_const _) (show Integrable (fun a=>(character ((h • X:D.H) a)).re) D.μ from (D.weyl_int _).re),←integral_const_mul,←integral_div]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul h X] with x q
  rw [q,Pi.smul_apply,smul_eq_mul]
  exact formula p _

open Spectral
theorem second_limit:Tendsto (fun n=>second (gap n) (D.weyl (gap n • X))) atTop (𝓝 (‖X‖^2)):=by
  simp_rw [fun n=>second_weyl D X (gap_pos n),D.l2]
  apply tendsto_integral_of_dominated_convergence (fun x=>X x^2)
  · intro n
    have z:Continuous (fun y:ℝ=>y^2*(sinc (gap n*y/2))^2):=
      (continuous_id'.pow _).mul ((continuous_sinc.comp ((continuous_const.mul continuous_id').div_const _)).pow _)
    exact z.comp_aestronglyMeasurable (Lp.memLp X).1
  · exact D.sq_int X
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) (by rw [←sq_abs];exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _))
  filter_upwards with x
  have v:=(gaps.mul_const (X x)).div_const 2
  rw [zero_mul,zero_div] at v
  simpa using (((continuous_sinc.tendsto 0).comp v).pow 2).const_mul (X x^2)

theorem weyl_norm (Y:D.H) (p:∀ r:ℝ,D.weyl (r • X)=D.weyl (r • Y)):‖X‖^2=‖Y‖^2:=by
  have v:=D.second_limit X
  simp_rw [p] at v
  exact tendsto_nhds_unique v (D.second_limit Y)

end Law
end UV.PhotonLimit
