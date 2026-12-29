import UV.OpticalEndpointFormSupports

/-! The weighted radial flux is smooth with compact support inside the open interval. Its derivative divided by the square root of the density is a bounded column. -/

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
def flux (x:C V) (r:ℝ):=d.f r • deriv (wave π₀ x) r
def force (x:C V) (r:ℝ):=(√(d.f r))⁻¹ • deriv (d.flux π₀ x) r

theorem flux_smooth (x:C V):ContDiff ℝ ∞ (d.flux π₀ x):=
  smoothInside d.c (contDiff_infty_iff_deriv.mp (wave_smooth π₀ x)).2 (dWithin (wave_support π₀ x))

theorem flux_in (x:C V) : tsupport (d.flux π₀ x)⊆interval:=
  (tsupport_smul_subset_right d.f _).trans (dWithin (wave_support π₀ x))

theorem force_cont (x:C V):Continuous (d.force π₀ x):=
  continuousInside (d.c.continuousOn.sqrt.inv₀ (fun _ h=>(sqrt_pos.mpr (d.pos h)).ne'))
    (contDiff_infty_iff_deriv.mp (d.flux_smooth π₀ x)).2.continuous (dWithin (d.flux_in π₀ x))

theorem force_bd (x:C V):∃ A:ℝ,0≤A ∧ ∀ᵐ r ∂dr,‖d.force π₀ x r‖≤A:=by
  obtain ⟨C,b⟩:= (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (d.force_cont π₀ x).continuousOn
  exact ⟨max 0 C,le_max_left ..,radial_ae.mono fun r hr=>
    (b r (Ioo_subset_Icc_self hr)).trans (le_max_right ..)⟩

end Chart

end UV.WilsonForm
