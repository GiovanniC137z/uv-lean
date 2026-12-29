import UV.OpticalEndpointFormLehmann

/-! Ground-relative spectral measures for arbitrary bounded smeared endpoints. Both the complex correlation and its exact equal-time normalization are included. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ} {μ:ℝ}
variable [CompleteSpace X] (c:Closed ι q) (a:Trial ι q) (f:Bottom ι q μ)

open UV.PauliFierz.Spectral

def PositiveEndpoints (c:Closed ι q) (μ:ℝ) (x:X):Prop:=
  ∀ B:X→L[ℂ]X,∃ ρ:Measure ℝ,IsFiniteMeasure ρ ∧ (∀ᵐ E ∂ρ,0≤E) ∧
    ρ.real univ=‖B x‖^2 ∧ ∀ t:ℝ,0≤t→Integrable (fun E=>exp (-t*E)) ρ ∧
      (↑(∫ E,exp (-t*E) ∂ρ):ℂ)=(exp (t*μ):ℂ)*⟪B x,heat c.R t (B x)⟫

include a f
theorem endpoints {x:X} (h:‖x‖=1):PositiveEndpoints c μ x:=by
  letI :Nontrivial X:=⟨x,0,fun e=>by rw [e,norm_zero] at h;exact zero_ne_one h⟩
  intro B
  refine ⟨spectral c μ (B x),finite ..,spectral_nn c a f _,spectral_mass c a _ _,fun t ht=>?_⟩
  obtain ⟨i,w⟩:=spectral_heat c a (B x) μ ht
  refine ⟨i,?_⟩
  rw [w,Complex.ofReal_mul]
  congr 1
  apply Complex.conj_eq_iff_re.mp
  rw [inner_conj_symm]
  exact (heat_sa c.R t).isSymmetric _ _

end Lowest

end UV.WilsonForm
