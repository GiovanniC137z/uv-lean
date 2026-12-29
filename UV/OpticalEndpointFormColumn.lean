import UV.OpticalEndpointFormIntegration

/-! Column control in the weighted radial Hilbert norm. The factor of unit interval length is retained explicitly. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}

namespace Chart
variable (d:Chart)

theorem chart_l1 (π₀:V→ₗ[ℂ] S) (x:C V):
    (∫ r,‖d.field π₀ x r‖ ∂dr)≤√(dr.real univ)*‖d.lift π₀ x‖:=by
  have i:=d.field_mem π₀ x
  have b:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=dr)
    (f:=fun _=>(1:ℝ)) (g:=fun r=>‖d.field π₀ x r‖) Real.HolderConjugate.two_two
    (.of_forall fun _=>zero_le_one) (.of_forall fun _=>norm_nonneg _)
    (memLp_const 1) (by simpa using i.norm)
  have y:(∫ r,‖d.field π₀ x r‖^2 ∂dr)=‖d.lift π₀ x‖^2:=by
    rw [d.mass]
    apply integral_congr_ae
    filter_upwards [radial_ae] with r hr
    rw [Chart.field,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (d.pos hr).le]
  simpa only [one_mul,rpow_two,←sqrt_eq_rpow,one_pow,integral_const,smul_eq_mul,mul_one,y,
    sqrt_sq (norm_nonneg _)] using b

theorem column_bound {g:ℝ→ℂ} {x:C V} (m:AEStronglyMeasurable g dr)
    {A:ℝ} (a:0≤A) (b:∀ᵐ r ∂dr, ‖g r‖≤A*‖d.field π₀ x r‖):
    Integrable g dr ∧ ‖∫ r,g r ∂dr‖≤A*√(dr.real univ)*‖d.lift π₀ x‖:=by
  have i:=(d.field_mem π₀ x).integrable (by norm_num:1≤(2:ℝ≥0∞))
  have p:=i.norm.const_mul A
  have j:=p.mono' m b
  refine ⟨j,(norm_integral_le_integral_norm _).trans ((integral_mono_ae j.norm p b).trans ?_)⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (d.chart_l1 π₀ x) a


end Chart

end UV.WilsonForm
