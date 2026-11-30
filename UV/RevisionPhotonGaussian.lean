import UV.RevisionSpectrumRigidity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact connected response of a real transverse Gaussian coordinate
weighted by a twice differentiable density. The moments are taken under the
same Gaussian with the free variance, including after both differentiations. -/
noncomputable section
namespace UV.RevisionSpectrum
open Real ProbabilityTheory MeasureTheory
open scoped NNReal

private theorem gaussian_dens_integrable {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ}
    (h : Integrable f (gaussianReal 0 v)) : Integrable (fun x => gaussianPDFReal 0 v x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ hv,integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa only [toReal_gaussianPDF,smul_eq_mul] using h

private theorem gaussian_dens_deriv (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(v:ℝ)⁻¹ * x * gaussianPDFReal 0 v x) x := by
  unfold gaussianPDFReal
  simp only [sub_zero]
  convert (((((hasDerivAt_id x).pow 2).neg).div_const (2*(v:ℝ))).exp.const_mul
    (sqrt (2*π*(v:ℝ)))⁻¹) using 1
  simp only [Pi.neg_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,pow_one,Nat.reduceSub]
  ring

/-- One Gaussian integration by parts on the whole real line, allowing
unbounded weights with the indicated absolute moments. -/
theorem gaussian_coordinate_stein {v : ℝ≥0} (hv : 0<v) {f f' : ℝ → ℝ}
    (df : ∀ x, HasDerivAt f (f' x) x)
    (h₀ : Integrable f (gaussianReal 0 v)) (h₁ : Integrable f' (gaussianReal 0 v))
    (hx : Integrable (fun x => x * f x) (gaussianReal 0 v)) :
    (∫ x, x * f x ∂gaussianReal 0 v) = (v:ℝ) * ∫ x, f' x ∂gaussianReal 0 v := by
  let p := gaussianPDFReal 0 v
  let dp := fun x : ℝ => -(v:ℝ)⁻¹ * x * p x
  have i₀ := gaussian_dens_integrable hv.ne' h₀
  have i₁ := gaussian_dens_integrable hv.ne' h₁
  have ix := gaussian_dens_integrable hv.ne' hx
  have order (x : ℝ) : f x * dp x = -(v:ℝ)⁻¹ * (p x * (x*f x)) := by dsimp [dp]; ring
  have integ : Integrable (f * dp) := (ix.const_mul (-(v:ℝ)⁻¹)).congr (.of_forall fun x => (order x).symm)
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable df (gaussian_dens_deriv v)
    integ (by simpa only [Pi.mul_def,mul_comm] using i₁) (by simpa only [Pi.mul_def,mul_comm] using i₀)
  change (∫ x, f x * dp x) = -(∫ x, f' x * p x) at ibp
  simp only [order,integral_const_mul] at ibp
  simp only [integral_gaussianReal_eq_integral_smul hv.ne',smul_eq_mul]
  change (∫ x, p x*(x*f x)) = (v:ℝ)*(∫ x, p x * f' x)
  rw [show (∫ x, p x * f' x) = ∫ x, f' x * p x by simp only [mul_comm]]
  have nz : (v:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
  field_simp [nz] at ibp
  simpa only [mul_assoc] using neg_inj.mp ibp

/-- With the same positive partition in every term, twice integrating
by parts gives the exact interacting variance minus its free value. -/
theorem gaussian_weighted_response {v : ℝ≥0} (hv : 0<v) (D D₁ D₂ : ℝ → ℝ)
    (d₁ : ∀ x, HasDerivAt D (D₁ x) x) (d₂ : ∀ x, HasDerivAt D₁ (D₂ x) x)
    (hD : Integrable D (gaussianReal 0 v)) (h₁ : Integrable D₁ (gaussianReal 0 v))
    (h₂ : Integrable D₂ (gaussianReal 0 v))
    (hX : Integrable (fun x => x*D x) (gaussianReal 0 v))
    (hX₁ : Integrable (fun x => x*D₁ x) (gaussianReal 0 v))
    (hXX : Integrable (fun x => x^2*D x) (gaussianReal 0 v))
    (hZ : 0<∫ x, D x ∂gaussianReal 0 v) :
    let μ := gaussianReal 0 v
    let Z := ∫ x, D x ∂μ
    let mean := (∫ x, x*D x ∂μ)/Z
    (∫ x, x^2*D x ∂μ)/Z - mean^2 - (v:ℝ) =
      (v:ℝ)^2*((∫ x, D₂ x ∂μ)/Z - ((∫ x,D₁ x ∂μ)/Z)^2) := by
  intro μ Z mean
  have first := gaussian_coordinate_stein hv d₁ hD h₁ hX
  have deriv := gaussian_coordinate_stein hv d₂ h₁ h₂ hX₁
  have dx (x : ℝ) : HasDerivAt (fun t => t*D t) (D x+x*D₁ x) x := by
    simpa using (hasDerivAt_id x).mul (d₁ x)
  have second := gaussian_coordinate_stein hv dx hX (hD.add hX₁)
    (by simpa only [pow_two,mul_assoc] using hXX)
  simp only [←mul_assoc,←sq,integral_add hD hX₁,deriv] at second
  dsimp only [μ,Z,mean]
  rw [first,second]
  field_simp [hZ.ne']
  ring

end UV.RevisionSpectrum
