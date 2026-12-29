import UV.OpticalEndpointFormKinetic
import UV.OpticalEndpointFormColumn

/-! Integration by parts is done on the actual test interval. Both boundary terms vanish and the flux derivative represents the kinetic column. -/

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

variable (π₀)
theorem to_closed_interval {A:Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f:ℝ→A):
    (∫ r in (0:ℝ)..1,f r)=(∫ r,f r ∂dr):=by
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
theorem parts (x y:C V): d.kinetic π₀ x y= -∫ r,⟪d.field π₀ x r,d.force π₀ y r⟫ ∂dr:=by
  have a:=d.flux_smooth π₀ y
  have b:Continuous (deriv (d.flux π₀ y)):=(contDiff_infty_iff_deriv.mp a).2.continuous
  let k:=fun r=>⟪wave π₀ x r,deriv (d.flux π₀ y) r⟫
  let j:=fun r=>⟪deriv (wave π₀ x) r,d.flux π₀ y r⟫
  have c:Continuous k:=(wave_smooth π₀ x).continuous.inner b
  have l:Continuous j:=(contDiff_infty_iff_deriv.mp (wave_smooth π₀ x)).2.continuous.inner a.continuous
  have g:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun r _=>(wave_deriv π₀ x r).inner ℂ ((a.differentiable (by simp) r).hasDerivAt))
    ((c.add l).intervalIntegrable ..)
  have z {r:ℝ} (hr:r∉interval):wave π₀ x r=0:=
    Function.notMem_support.mp (fun k=>hr (wave_support π₀ x (subset_closure k)))
  rw [to_closed_interval,integral_add (integral_cont c) (integral_cont l),
    z (r:=1) (by simp [interval]),z (r:=0) (by simp [interval]),
    inner_zero_left,inner_zero_left,sub_self,add_comm] at g
  refine (eq_neg_of_add_eq_zero_left g).trans (congrArg Neg.neg ?_)
  apply integral_congr_ae
  filter_upwards [radial_ae] with r hr
  unfold k field force
  rw [←Complex.coe_smul,←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
    inner_smul_right,←mul_assoc,←Complex.ofReal_mul,
    mul_inv_cancel₀ (sqrt_pos.mpr (d.pos hr)).ne',Complex.ofReal_one,one_mul]

theorem kinetic_column (y:C V):
    ∃ A:ℝ,∀ x:C V,(d.kinetic π₀ x y).re≤A*‖d.lift π₀ x‖:=by
  obtain ⟨A,h,l⟩:=d.force_bd π₀ y
  refine ⟨A*√(dr.real univ),fun x=>?_⟩
  rw [d.parts]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_neg]
  have m:=(d.field_mem π₀ x).1.inner (𝕜:=ℂ) (d.force_cont π₀ y).aestronglyMeasurable
  refine (d.column_bound m h ?_).2
  filter_upwards [l] with r hr
  rw [mul_comm A]
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))


end Chart

end UV.WilsonForm
