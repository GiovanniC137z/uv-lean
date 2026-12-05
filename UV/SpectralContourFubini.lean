import UV.ScalarLineSide
import UV.SectorPlaneContourOrdering
import Mathlib.MeasureTheory.Integral.Prod

/-! The canonical spectral orderer on a fixed sector plane at positive
height. A Stieltjes-weighted spectral entry suffices for absolute Fubini
against compact tests, even when the unweighted entry has infinite mass. -/
noncomputable section
open MeasureTheory Filter Set UV.Carrier
open scoped Topology
namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E]

def Plane.spectralContourCoefficient (d : Plane E) (ε : Evolution) (h : Height) (D : ℝ) : ℂ :=
  ((d.eta ε : ℂ) * Complex.I) * d.poleCoefficient ε h D

theorem Plane.spectral_contour_coefficient_lift (d : Plane E) (ε : Evolution) (h : Height) (D : ℝ) :
    directed (d.spectralContourCoefficient ε h D) =
      directed ((d.eta ε : ℂ) * Complex.I) * d.poleInverse ε h D := by
  rw [Plane.spectralContourCoefficient, directed_mul, d.pole_inverse_complex, d.pole_coefficient_eq_inv]
  rfl

private theorem Plane.spectral_contour_growth (d : Plane E) (ε : Evolution) (h : Height)
    {s w R : ℝ} (hw : |w| ≤ R) :
    (1+s) * ‖d.spectralContourCoefficient ε h (w-s)‖ ≤ (1+R)/(h:ℝ)+1 := by
  let Z := d.shiftedShellCoefficient ε h (w-s)
  have hη : |d.eta ε| = 1 := by
    rcases sq_eq_one_iff.mp (d.eta_sq ε) with he | he <;> simp [he]
  have h₁ : |w-s| ≤ ‖Z‖ := by simpa [Z,Plane.shiftedShellCoefficient] using Complex.abs_re_le_norm Z
  have h₂ : (h:ℝ) ≤ ‖Z‖ := by
    simpa [Z,Plane.shiftedShellCoefficient,abs_mul,hη,abs_of_pos h.property] using Complex.abs_im_le_norm Z
  have hZ : 0 < ‖Z‖ := h.property.trans_le h₂
  have hR : 0 ≤ R := (abs_nonneg w).trans hw
  have hs' : s ≤ R + ‖Z‖ := by linarith [le_abs_self w, neg_le_abs (w-s)]
  have hK : ‖d.spectralContourCoefficient ε h (w-s)‖ = ‖Z‖⁻¹ := by
    simp [Plane.spectralContourCoefficient, d.pole_coefficient_eq_inv, Complex.norm_real, Real.norm_eq_abs, hη, Z]
  rw [hK, ← div_eq_mul_inv, div_le_iff₀ hZ, add_mul, one_mul]
  have hconst : 1+R ≤ ((1+R)/(h:ℝ))*‖Z‖ := by
    calc 1+R = ((1+R)/(h:ℝ))*(h:ℝ) := (div_mul_cancel₀ _ h.property.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (div_nonneg (by linarith) h.property.le)
  linarith

private theorem Plane.spectral_weighted_bound (d : Plane E) (ε : Evolution) (h : Height)
    {s w R : ℝ} (hs : 0 ≤ s) (hw : |w| ≤ R) (a : ℝ) :
    ‖(a : ℂ) * d.spectralContourCoefficient ε h (w-s)‖ ≤
      ((1+R)/(h:ℝ)+1) * ‖a/(1+s)‖ := by
  have hp : 0 < 1+s := by linarith
  rw [norm_mul, Complex.norm_real, norm_div, Real.norm_of_nonneg hp.le]
  calc
    ‖a‖ * _ = (‖a‖/(1+s)) * ((1+s)*‖d.spectralContourCoefficient ε h (w-s)‖) := by field_simp
    _ ≤ _ := by rw [mul_comm ((1+R)/(h:ℝ)+1)]; exact mul_le_mul_of_nonneg_left
                  (d.spectral_contour_growth ε h hw) (by positivity)

def Plane.spectralContourPair (d : Plane E) (ε : Evolution) (h : Height)
    (ν : Measure ℝ) (A f : ℝ → ℝ) : QuotientCarrier :=
  ∫ w : ℝ, directed (f w : ℂ) * (∫ s : ℝ, directed (A s : ℂ) *
    (directed ((d.eta ε : ℂ) * Complex.I) * d.poleInverse ε h (w-s)) ∂ν)

theorem Plane.spectral_contour_fubini (d : Plane E) (ε : Evolution) (h : Height)
    (ν : Measure ℝ) [SFinite ν] (A : ℝ → ℝ) (hA : Measurable A)
    (hnonneg : ∀ᵐ s ∂ν, 0 ≤ s) (hweighted : Integrable (fun s => A s / (1+s)) ν)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    d.spectralContourPair ε h ν A f =
      directed (∫ s, (A s : ℂ) * (∫ w, (f w : ℂ) * d.spectralContourCoefficient ε h (w-s)) ∂ν) := by
  let K := d.spectralContourCoefficient ε h
  have hK : Continuous K := continuous_const.mul (d.pole_coefficient_continuous ε h)
  have hAc := Complex.continuous_ofReal.measurable.comp hA
  have hfc := Complex.continuous_ofReal.comp hf
  let B (w s : ℝ) := (A s : ℂ) * K (w-s)
  let G (z : ℝ × ℝ) := (f z.1 : ℂ) * B z.1 z.2
  have hB (w : ℝ) : Integrable (B w) ν := by
    refine (hweighted.norm.const_mul ((1+|w|)/(h:ℝ)+1)).mono'
      ((hAc.mul (hK.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
    exact hnonneg.mono fun s hpos => d.spectral_weighted_bound ε h hpos (le_refl |w|) (A s)
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn continuous_id.continuousOn
  have hG : Integrable G (volume.prod ν) := by
    have hi := ((hf.integrable_of_hasCompactSupport (μ := volume) hs).norm).mul_prod
      (hweighted.norm.const_mul ((1+R)/(h:ℝ)+1))
    apply hi.mono' (((hfc.measurable.comp measurable_fst).mul
      ((hAc.comp measurable_snd).mul (hK.measurable.comp (measurable_fst.sub measurable_snd)))).aestronglyMeasurable)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hnonneg] with z hz
    by_cases hfw : f z.1 = 0
    · simp [hfw]
    · dsimp only [Function.comp_apply]
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (d.spectral_weighted_bound ε h hz
        (hR _ (subset_tsupport f hfw)) (A z.2)) (norm_nonneg _)
  unfold Plane.spectralContourPair
  have he (w : ℝ) : (∫ s : ℝ, directed (A s : ℂ) *
      (directed ((d.eta ε : ℂ) * Complex.I) * d.poleInverse ε h (w-s)) ∂ν) = directed (∫ s, B w s ∂ν) := by
    rw [← directed_integral (hB w)]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      dsimp only [B,K]
      rw [directed_mul (A s : ℂ),d.spectral_contour_coefficient_lift]
  simp_rw [he, ← directed_mul, ← integral_const_mul]
  rw [directed_integral hG.integral_prod_left]
  congr 1
  change (∫ w : ℝ, ∫ s : ℝ, (f w : ℂ) * B w s ∂ν) = _
  rw [integral_integral_swap hG]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by dsimp only [B,K]; ring

end UV.SectorPlane
