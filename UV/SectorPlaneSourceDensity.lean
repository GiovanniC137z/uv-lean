import UV.SectorPlaneGaugeData
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Intrinsic source identities on a fixed copy. Dirac distributions are used
as measures, so the coordinate delta is never treated as a Lebesgue density. -/
noncomputable section
namespace UV.SectorPlane
open MeasureTheory MeasureTheory.Measure Set Real

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The coordinate Dirac divided by the positive density in its integration
slot. It is paired against the density of the same copy. -/
def densityDirac (r : Ω → ℝ) (x : Ω) : Measure Ω :=
  (ENNReal.ofReal (r x))⁻¹ • Measure.dirac x

theorem density_dirac_cancel (r : Ω → ℝ) (x : Ω) (hr : 0<r x) :
    (densityDirac r x).withDensity (fun y => ENNReal.ofReal (r y))=Measure.dirac x := by
  rw [densityDirac,withDensity_smul_measure,withDensity_congr_ae (ae_eq_dirac (a:=x) (fun y => ENNReal.ofReal (r y)))]
  change (ENNReal.ofReal (r x))⁻¹ • (dirac x).withDensity (fun _ => ENNReal.ofReal (r x)) = dirac x
  rw [withDensity_const,smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,one_smul]

theorem density_dirac_test {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (r : Ω → ℝ) (x : Ω) (hr : 0<r x) (f : Ω → B) :
    (∫ y, f y ∂(densityDirac r x).withDensity (fun y => ENNReal.ofReal (r y)))=f x := by
  rw [density_dirac_cancel r x hr,integral_dirac]

/-- A perturbation of one source slot. The copy may have an independent
identifier even when its assigned plane data agree with another copy. -/
theorem labelled_source_derivative {A I : Type*} [DecidableEq A] [DecidableEq I]
    (J : A → I → Ω → ℝ) (f : Ω → ℝ) (field varied : A) (copy other : I)
    (r : I → Ω → ℝ) (x : Ω) (hr : 0<r other x) (t : ℝ) :
    HasDerivAt (fun h : ℝ => J field copy x +
      h*(if field=varied ∧ copy=other then f x else 0))
      (∫ y, (if field=varied ∧ copy=other then f y else 0)
        ∂(densityDirac (r other) x).withDensity (fun y => ENNReal.ofReal (r other y))) t := by
  rw [density_dirac_test _ _ hr]
  simpa only [one_mul] using ((hasDerivAt_id t).mul_const (if field=varied ∧ copy=other then f x else 0)).const_add (J field copy x)

/-- Pulling an ambient test back to the labeled affine copy preserves its
assigned unit carrier, centered coordinate and offset in the source identity. -/
theorem locked_source_identity {E A I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq A] [DecidableEq I] (plane : I → Plane E) (J : A → I → ℝ×Spatial → ℝ)
    (f : E×Spatial → ℝ) (field varied : A) (copy other : I) (x : ℝ×Spatial) :
    let test := fun y : ℝ×Spatial => f ((plane other).embedGTL y.1 y.2)
    HasDerivAt (fun h : ℝ => J field copy x+h*(if field=varied ∧ copy=other then test x else 0))
      (∫ y,(if field=varied ∧ copy=other then test y else 0) ∂Measure.dirac x) 0 := by
  intro test
  rw [←density_dirac_cancel (fun _ : ℝ×Spatial => (1:ℝ)) x zero_lt_one]
  exact labelled_source_derivative J test field varied copy other (fun _ _ => (1:ℝ)) x zero_lt_one 0

omit [MeasurableSingletonClass Ω] in
/-- Transport of an integral kernel from r(y) dμ(y) to dμ(y). Each endpoint
acquires one positive square root. The kernel and its input can be complex.
The integral is taken in the same source slot throughout. -/
theorem half_density_kernel (μ : Measure Ω) (r : Ω → ℝ) (hr : ∀ x,0<r x) (meas : Measurable r)
    (K : Ω → Ω → ℂ) (f : Ω → ℂ) (x : Ω) :
    (√(r x):ℂ)*(∫ y, K x y*((√(r y):ℂ)⁻¹*f y) ∂μ.withDensity (fun y => ENNReal.ofReal (r y))) =
      ∫ y, ((√(r x):ℂ)*K x y*(√(r y):ℂ))*f y ∂μ := by
  have mh : Measurable (fun y => ENNReal.ofReal (r y)) := ENNReal.measurable_ofReal.comp meas
  rw [integral_withDensity_eq_integral_toReal_smul mh
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have sq : (√(r y):ℂ)^2=(r y:ℂ) := by exact_mod_cast sq_sqrt (hr y).le
  have nz : (√(r y):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (hr y)).ne'
  simp only [ENNReal.toReal_ofReal (hr y).le,Complex.real_smul]
  rw [←sq]; field_simp

omit [MeasurableSingletonClass Ω] in
/-- The squared Hilbert norm is preserved when the density and its square
root are transported. The equality also records infinite norm on either side. -/
theorem half_density_norm (μ : Measure Ω) (r : Ω → ℝ) (hr : ∀ x,0≤r x) (meas : Measurable r)
    (f : Ω → ℂ) (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (‖(√(r x):ℂ)*f x‖^2) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ.withDensity (fun x => ENNReal.ofReal (r x)) := by
  have mh : Measurable (fun y => ENNReal.ofReal (r y)) := ENNReal.measurable_ofReal.comp meas
  rw [lintegral_withDensity_eq_lintegral_mul μ mh (by fun_prop)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt (hr x),
    ENNReal.ofReal_mul (hr x)]

end UV.SectorPlane
