import UV.SpinNormalFrame

/-! Anti-parallel and parallel spin transport in the neutral Hom bundle.
The first calculation fixes the connection by the Leibniz rule. -/
noncomputable section
open scoped ComplexConjugate
namespace UV.SpinNormalFrame

theorem same_transition (ζ u v : ℂ) (hz : ‖ζ‖ = 1) :
    ζ * u * conj (ζ*v) = u * conj v := by
  rw [map_mul,show ζ*u*(conj ζ*conj v) = ζ*conj ζ*(u*conj v) by ring,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  simp

def hom (w r : ℝ) (u : ℝ → ℂ) (θ : ℝ) :=
  deriv u θ - Complex.I*(w:ℂ)*(4*(r:ℂ)^3)*u θ

theorem hom_connection (a b q A r θ : ℝ) (f v : ℝ → ℂ)
    (hf : DifferentiableAt ℝ f θ) (hv : DifferentiableAt ℝ v θ) :
    connection a q A r (fun s => f s * v s) θ - f θ * connection b q A r v θ =
      hom ((a-b)/2) r f θ * v θ := by
  unfold connection hom
  rw [(hf.hasDerivAt.fun_mul hv.hasDerivAt).deriv]
  push_cast
  ring

def down (u : ℝ → ℂ) (x : ℝ) := u x / (x:ℂ)^2
def flux (u : ℝ → ℂ) (x : ℝ) := (x:ℂ)^4 * deriv (down u) x

theorem flux_derivative {r : ℝ} {u : ℝ → ℂ} {u₂ : ℂ} (hr : r ≠ 0)
    (hu : DifferentiableAt ℝ u r) (hu₂ : HasDerivAt (deriv u) u₂ r)
    (hs : ∀ᶠ x in nhds r, DifferentiableAt ℝ u x) :
    HasDerivAt (flux u) ((r:ℂ)^2*u₂ - 2*u r) r := by
  have d := (hasDerivAt_id' r).ofReal_comp
  have e : HasDerivAt (fun x : ℝ => (x:ℂ)^2 * deriv u x - 2*(x:ℂ)*u x)
      ((r:ℂ)^2*u₂ - 2*u r) r := by
    convert (((d.pow 2).fun_mul hu₂).sub ((d.const_mul 2).fun_mul hu.hasDerivAt)) using 1
    simp
    ring
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [hs,eventually_ne_nhds hr] with x hx h0
  have X : (x:ℂ) ≠ 0 := by exact_mod_cast h0
  unfold flux down
  erw [(hx.hasDerivAt.div ((hasDerivAt_id' x).ofReal_comp.pow 2) (pow_ne_zero _ X)).deriv]
  simp
  field_simp

/-- Exact inverse-square potential on the zero Fourier component. The
radial divergence is taken with density r⁴ before the unitary conjugation. -/
theorem neutral_zero_generator (a b θ : ℝ) {r : ℝ} {u : ℝ → ℂ} {u₂ : ℂ} (hr : r ≠ 0)
    (hu : DifferentiableAt ℝ u r) (hu₂ : HasDerivAt (deriv u) u₂ r)
    (hs : ∀ᶠ x in nhds r, DifferentiableAt ℝ u x) :
    let w := (a-b)/2
    (r:ℂ)^2 * (-deriv (flux u) r / (r:ℂ)^4 -
      hom w r (hom w r (fun _ => down u r)) θ / (r:ℂ)^8) =
      -u₂ + (2+16*(w:ℂ)^2)/(r:ℂ)^2 * u r := by
  intro w
  have X : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  have hθ : hom w r (fun _ => down u r) =
      (fun _ => -Complex.I * (w:ℂ) * (4*(r:ℂ)^3) * down u r) := by
    funext
    simp [hom]
  rw [(flux_derivative hr hu hu₂ hs).deriv,hθ]
  simp only [hom,deriv_const,down]
  field_simp
  linear_combination -(r:ℂ)^4 * 16*(w:ℂ)^2 * u r * Complex.I_sq

end UV.SpinNormalFrame
