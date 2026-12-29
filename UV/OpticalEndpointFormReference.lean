import UV.OpticalEndpointFormSlice

/-! The reference radial value is the genuine infimum of the kinetic plus angular form over normalized scalar tests. It is finite for every integer sector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band


variable (d:Chart) (j:ℤ)
def angularPart {V S:Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (π₀:V→ₗ[ℂ] S) : Form V:=fun r x y=>(angular d j r:ℂ)*⟪π₀ x,π₀ y⟫
theorem ang_reg {V S:Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (π₀:V→ₗ[ℂ] S) :Regular π₀ (angularPart d j π₀):=by
  apply regular_scalar
  · exact measurable_const.div (d.m.pow_const _)
  · exact continuousOn_const.div (d.c.continuousOn.pow 2) (fun _ h=>(pow_pos (d.pos h) _).ne')
  exact fun _ _=>div_nonneg (sq_nonneg _) (sq_nonneg _)

abbrev bare:=d.diagonal scalar (angularPart d j scalar)
def β:=infimum (rad d) (bare d j)
theorem bare_p:Principal (rad d) (bare d j):=by
  have a:=ang_reg d j scalar
  exact d.principal (π₀:=scalar) Function.injective_id denseRange_id a.fibre a.2.2.1 a.2.2.2

theorem normalized:∃ x:C ℂ,‖rad d x‖=1:=by
  let y:=Lp.const 2 dr (1:ℂ)
  have p:‖y‖=1:=by
    rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num),Measure.real,Measure.restrict_apply_univ,
      Real.volume_Ioo]
    norm_num
  obtain ⟨x,h⟩:=(d.total (π₀:=scalar) denseRange_id).exists_dist_lt y zero_lt_one
  have k:0<‖rad d x‖:=norm_pos_iff.mpr fun z=>by
    rw [show d.lift scalar x=0 from z,dist_zero_right,p] at h
    exact lt_irrefl _ h
  exact ⟨((‖rad d x‖⁻¹:ℝ):ℂ) • x,by rw [map_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ k.ne']⟩

theorem reference : 0≤β d j ∧ Bottom (rad d) (bare d j) (β d j):=by
  have p:=bare_p d j
  exact bottom p.toPairing p.faithful (normalized d) (fun x=>by simpa using p.nn x)

end Lowest

end UV.WilsonForm
