import UV.PauliFierzMixture

/-! The open-line energy-frequency tail from the actual measure at fixed spatial momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

def evenKernel (w q:ℝ):=2*q/(w^2+q^2)
theorem even_bound {q:ℝ} (a:0<q) (w:ℝ) :
    ‖w^2*evenKernel w q‖≤2*q:=by
  unfold evenKernel
  rw [Real.norm_of_nonneg (by positivity),←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [show 0<2*q*q^2 by positivity]
theorem even_limit (q:ℝ) :
    Tendsto (fun w:ℝ=>w^2*evenKernel w q) atTop (𝓝 (2*q)):=by
  have b:Tendsto (fun w:ℝ=>(w^2)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (by decide : (2:ℕ)≠0))
  have l:=(tendsto_const_nhds (x:=2*q)).div
    ((tendsto_const_nhds (x:=(1:ℝ))).add (b.mul_const (q^2))) (by norm_num)
  rw [zero_mul,add_zero,div_one] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  dsimp [evenKernel]
  have c:0<w^2+q^2:=by positivity
  have d:0<1+(w^2)⁻¹*q^2:=by positivity
  field_simp

theorem open_tail:
    Tendsto (fun w:ℝ=>w^2*∫ q,evenKernel w q ∂B.ρ x e) atTop (𝓝 (2*B.mean x e)):=by
  have a:= (B.rho_first x e).1.const_mul 2
  have h:=tendsto_integral_filter_of_dominated_convergence (μ:=B.ρ x e) (l:=atTop)
    (F:=fun w:ℝ=>fun q=>w^2*evenKernel w q) (f:=fun q=>2*q)
    (fun q=>2*q) (.of_forall fun w=>by unfold evenKernel;apply Measurable.aestronglyMeasurable;fun_prop)
    (.of_forall fun w=>(B.rho_above x e).mono fun _ h=>even_bound (B.rest.trans_le h) w)
    a (.of_forall even_limit)
  have g:(∫ q:ℝ,2*q ∂B.ρ x e)=2*B.mean x e:=by
    rw [integral_const_mul 2 (fun q:ℝ=>q),(B.rho_first x e).2]
  rw [g] at h
  simpa only [integral_const_mul] using h

end Charge

end UV.PauliFierz
