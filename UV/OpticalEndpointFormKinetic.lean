import UV.OpticalEndpointFormMomentum
import UV.OpticalEndpointFormIntegration

/-! Hermitian radial kinetic form in the open chart. The derivative of the trial section is taken in the fibre Hilbert norm. -/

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
def kinetic (x y:C V):=∫ r,⟪deriv (wave π₀ x) r,d.flux π₀ y r⟫ ∂dr

theorem integral_cont {A:Type} [NormedAddCommGroup A] {f:ℝ→A} (c:Continuous f):
    Integrable f dr:=(c.integrableOn_Icc (μ:=volume)).mono_set Ioo_subset_Icc_self

theorem kinetic_int (x y:C V):
    Integrable (fun r=>⟪deriv (wave π₀ x) r,d.flux π₀ y r⟫) dr:=
  integral_cont ((contDiff_infty_iff_deriv.mp (wave_smooth π₀ x)).2.continuous.inner
    (d.flux_smooth π₀ y).continuous)

def speed (r:ℝ) : C V→ₗ[ℂ] S where
  toFun x:=deriv (wave π₀ x) r
  map_add' x y:=by
    rw [show wave π₀ (x+y)=wave π₀ x + wave π₀ y from by funext t;simp [wave]]
    exact ((wave_deriv π₀ x r).add (wave_deriv π₀ y r)).deriv
  map_smul' c x:=by
    rw [show wave π₀ (c • x)=c • wave π₀ x from by funext t;simp [wave]]
    exact ((wave_deriv π₀ x r).const_smul c).deriv

theorem kinetic_form : Pairing (d.kinetic π₀):=by
  apply integrate_pairing (p:=fun r x y=>⟪deriv (wave π₀ x) r,d.flux π₀ y r⟫) _ (d.kinetic_int π₀)
  intro r _
  simp only [flux,←Complex.coe_smul,inner_smul_right]
  exact (Pairing.pull (speed π₀ r)).times (d.f r)

theorem kinetic_re (x:C V):
    (d.kinetic π₀ x x).re=∫ r,d.f r*‖deriv (wave π₀ x) r‖^2 ∂dr:=by
  refine (integral_re (d.kinetic_int π₀ x x)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with r
  rw [flux,←Complex.coe_smul,inner_smul_right,norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact Complex.re_ofReal_mul ..

theorem kinetic_pos (x:C V):0≤(d.kinetic π₀ x x).re:=by
  rw [kinetic_re]
  exact integral_nonneg_of_ae (radial_ae.mono fun _ h=>mul_nonneg (d.pos h).le (sq_nonneg _))


end Chart

end UV.WilsonForm
