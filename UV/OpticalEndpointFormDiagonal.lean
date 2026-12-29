import UV.OpticalEndpointFormTotal
import UV.OpticalEndpointFormPotential
import UV.OpticalEndpointFormParts

/-! Positive diagonal contributions of arbitrary angular, photon, number and electrostatic size add to the radial kinetic energy. Only compact-interval column control enters the core argument. -/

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

def diagonal (π₀:V→ₗ[ℂ] S) (n:Form V) (x y:C V) := d.kinetic π₀ x y+d.potential n x y

variable [CompleteSpace S]
theorem principal (a:Function.Injective π₀) (b:DenseRange π₀) {n:Form V} (p:Fibre n)
    (j:Columns π₀ n) (l:∀ r∈interval,∀ z:V,0≤(n r z z).re):
    Principal (d.lift π₀) (d.diagonal π₀ n):=by
  refine ⟨(d.kinetic_form π₀).plus (d.potential_pair p),d.faithful a,d.total b,fun x=>?_,fun y=>?_⟩
  · rw [diagonal,Complex.add_re,d.potential_re p]
    exact add_nonneg (d.kinetic_pos π₀ x)
      (integral_nonneg_of_ae (radial_ae.mono fun r hr=>mul_nonneg (d.pos hr).le (l r hr _)))
  obtain ⟨D,k⟩:=d.kinetic_column π₀ y
  obtain ⟨G,m⟩:=d.potential_column p j y
  exact ⟨D+G,fun x=>by rw [diagonal,Complex.add_re,add_mul];exact add_le_add (k x) (m x)⟩


end Chart

end UV.WilsonForm
