import UV.OpticalEndpointFormChart

/-! A zero weighted vector has a zero representative throughout the open interval. The exact form norm in this chart has no boundary atoms. -/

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

theorem faithful (h:Function.Injective π₀) : Function.Injective (d.lift π₀):=by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x q
  have b:wave π₀ x=ᵐ[dr] (0:ℝ→S):=by
    have g:=d.lift_rep π₀ x
    rw [q] at g
    filter_upwards [radial_ae,g,Lp.coeFn_zero S 2 dr] with r hr hx hz
    exact (smul_eq_zero.mp (show √(d.f r) • wave π₀ x r=0 from hx.symm.trans hz)).resolve_left
      (sqrt_pos.mpr (d.pos hr)).ne'
  have z:=Measure.eqOn_open_of_ae_eq b isOpen_Ioo (wave_smooth π₀ x).continuous.continuousOn
    continuous_zero.continuousOn
  apply Subtype.ext;funext r
  by_cases hr:r∈interval
  · apply h
    change π₀ (x.val r)=π₀ 0
    rw [map_zero];exact z hr
  exact Function.notMem_support.mp (fun e=>hr (core_support x (subset_closure e)))

theorem mass (π₀:V→ₗ[ℂ] S) (x:C V):
    ‖d.lift π₀ x‖^2=∫ r,d.f r*‖wave π₀ x r‖^2 ∂dr:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner ..)]
  apply integral_congr_ae
  filter_upwards [d.lift_rep π₀ x,radial_ae] with r e h
  rw [e]
  rw [inner_self_eq_norm_sq,field,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (d.pos h).le]


end Chart

end UV.WilsonForm
