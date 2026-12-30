import UV.ContinueCollarDirac
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The differential expressions before closing the normal quadratic forms.
Both components use the same Abelian charge. -/
noncomputable section
open UV.ContinueCollarDirac
open scoped ComplexConjugate
namespace UV.SpinNormalFrame

/-- Local spin frame on the punctured normal chart. -/
def phase (k θ : ℝ) := Complex.exp ((k:ℂ)*θ*Complex.I)
def sectionMode (k : ℝ) (u : ℝ → ℂ) (r θ : ℝ) :=
  phase k θ * ((((r^2)⁻¹:ℝ):ℂ)*u r)

def connection (s q a r : ℝ) (f : ℝ → ℂ) (θ : ℝ) :=
  deriv f θ - Complex.I * ((s:ℂ)* (4*(r:ℂ)^3)/2 + q*a) * f θ

/-- Upper (s = −1) and lower (s = +1) entries of −iσ₁∇ᵣ − iσ₂ f⁻¹∇θ.
Here s always labels the *input* chirality. -/
def component (s q a : ℝ) (ψ : ℝ → ℝ → ℂ) (r θ : ℝ) :=
  -Complex.I * deriv (fun x => ψ x θ) r + (s:ℂ)/(r:ℂ)^4 * connection s q a r (ψ r) θ

theorem angular_mode (k s q a r θ : ℝ) (u : ℝ → ℂ) :
    connection s q a r (sectionMode k u r) θ =
    Complex.I * ((k:ℂ) - (s*(4*(r:ℂ)^3)/2 + q*a)) * sectionMode k u r θ := by
  have h := (((hasDerivAt_id' θ).ofReal_comp.const_mul (k:ℂ)).mul_const Complex.I).cexp
  unfold connection sectionMode phase
  rw [(h.mul_const _).deriv]
  simp
  ring

theorem spin_component {r s : ℝ} (hr : r ≠ 0) (hs : s^2=1) (k q a θ : ℝ)
    (u : ℝ → ℂ) (hu : DifferentiableAt ℝ u r) :
    (r:ℂ)^2*component s q a (sectionMode k u) r θ =
      phase k θ * (-Complex.I * (deriv u r - (s:ℂ)*(((k-q*a)/r^4 : ℝ):ℂ)*u r)) := by
  have d : DifferentiableAt ℝ (fun x : ℝ => (((x^2)⁻¹:ℝ):ℂ)*u x) r :=
    (((((hasDerivAt_id' r).pow 2).inv (pow_ne_zero _ hr)).ofReal_comp).differentiableAt).mul hu
  have H : (s:ℂ)^2=1 := by exact_mod_cast hs
  have R : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  unfold component
  rw [angular_mode]
  change (r:ℂ)^2 * (-Complex.I * deriv
    (fun x : ℝ => phase k θ * ((((x^2)⁻¹:ℝ):ℂ)*u x)) r + _) = _
  rw [(d.hasDerivAt.const_mul _).deriv]
  have e := quartic_radial_half_density_conjugation hr hu
  conv_rhs => rw [← e]
  unfold sectionMode
  push_cast
  field_simp
  linear_combination - phase k θ * (r:ℂ)^3 * 4 * u r * H

/-- The two modes of the conjugated operator, including the spin transition
η and the local normal Abelian connection a(r), and the two chiral squares. -/
theorem radial_dirac (n : ℤ) (η q θ : ℝ) (a : ℝ → ℝ)
    {u v : ℝ → ℂ} {r w' : ℝ} {u₂ v₂ : ℂ} (hr : r ≠ 0)
    (hW : HasDerivAt (fun x : ℝ => (n+η-q*a x)/x^4) w' r)
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r)
    (hu₂ : HasDerivAt (deriv u) u₂ r) (hv₂ : HasDerivAt (deriv v) v₂ r) :
    let k : ℝ := n+η
    let W := fun x : ℝ => (k-q*a x)/x^4
    (r:ℂ)^2 * component (-1) q (a r) (sectionMode k v) r θ = phase k θ * diracUpper W v r ∧
    (r:ℂ)^2 * component 1 q (a r) (sectionMode k u) r θ = phase k θ * diracLower W u r ∧
    diracUpper W (diracLower W u) r = -u₂ + ((W r : ℂ)^2+w')*u r ∧
    diracLower W (diracUpper W v) r = -v₂ + ((W r : ℂ)^2-w')*v r := by
  refine ⟨?_,?_,normal_mode_dirac_square hW hu hv hu₂ hv₂⟩
  · simpa [diracUpper] using spin_component hr (s:=-1) (by norm_num) (n+η) q (a r) θ v hv
  · simpa [diracLower] using spin_component hr (s:=1) (by norm_num) (n+η) q (a r) θ u hu

end UV.SpinNormalFrame
