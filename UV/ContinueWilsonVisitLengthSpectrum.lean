import UV.ContinueWilsonVisitContact
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! The single-visit length form factor uses both photon marks on the
same hop. Its high-frequency limit determines the axial sewing weight. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped FourierTransform Topology
namespace UV

def wilsonLengthResponse (w : ℝ → ℝ) (m : ℤ) : ℝ :=
  ∫ h, w h * ‖wilsonSegmentMark m h‖^2

theorem wilson_segment_square {m : ℤ} (hm : m≠0) (h : ℝ) :
    (m:ℝ)^2 * ‖wilsonSegmentMark m h‖^2 = 2*(1-cos ((m:ℝ)*h)) := by
  let z := Complex.exp (((m:ℝ)*h : ℝ)*Complex.I)
  have he : Complex.exp (Complex.I*(m:ℂ)*(h:ℂ))=z := by dsimp [z]; congr 1; push_cast; ring
  have hsq : ‖z-1‖^2 = 2*(1-cos ((m:ℝ)*h)) := by
    rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,Complex.norm_exp_ofReal_mul_I,Complex.normSq_one,
      map_one,mul_one,Complex.exp_ofReal_mul_I_re]
    ring
  rw [wilson_segment_formula hm,he,norm_div,norm_mul,Complex.norm_I,one_mul,
    show ‖(m:ℂ)‖ = |(m:ℝ)| by rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs],div_pow,sq_abs]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (Int.cast_ne_zero.mpr hm))]
  exact hsq

private theorem cos_integrable {w : ℝ → ℝ} (hw : Integrable w) (m : ℤ) :
    Integrable (fun h => w h * cos ((m:ℝ)*h)) :=
  by
    simpa only [mul_comm] using hw.bdd_mul (f := fun h => cos ((m:ℝ)*h))
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ⟨1,fun _ => abs_cos_le_one _⟩

theorem wilson_length_spectrum {w : ℝ → ℝ} (hw : Integrable w) {m : ℤ} (hm : m≠0) :
    (m:ℝ)^2 * wilsonLengthResponse w m = 2*((∫ h, w h) - ∫ h, w h*cos ((m:ℝ)*h)) := by
  rw [wilsonLengthResponse,←integral_const_mul,←integral_sub hw (cos_integrable hw m),←integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun h => ?_)
  dsimp only [Pi.sub_apply]
  nlinarith [congrArg (fun t : ℝ => w h*t) (wilson_segment_square hm h)]

private theorem cosine_integral_limit {w : ℝ → ℝ} (hw : Integrable w) :
    Tendsto (fun m : ℤ => ∫ h, w h*cos ((m:ℝ)*h)) cofinite (𝓝 0) := by
  let a : ℝ := -(2*π)⁻¹
  have ha : a≠0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hlim := (Real.zero_at_infty_fourierIntegral (fun h => (w h:ℂ))).comp
    ((tendsto_cocompact_mul_right₀ ha).comp Int.tendsto_coe_cofinite)
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hlim
  apply hreal.congr fun m => ?_
  dsimp only [Function.comp_apply]
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  have hz (h : ℝ) : -2*π*h*((m:ℝ)*a)=(m:ℝ)*h := by dsimp [a]; field_simp
  simp_rw [hz,smul_eq_mul]
  have hi : Integrable (fun h : ℝ => Complex.exp ((((m:ℝ)*h:ℝ):ℂ)*Complex.I)*(w h:ℂ)) := by
    exact hw.ofReal.bdd_mul (f := fun h => Complex.exp ((((m:ℝ)*h:ℝ):ℂ)*Complex.I))
      (by apply Continuous.aestronglyMeasurable; fun_prop) ⟨1,fun _ => (Complex.norm_exp_ofReal_mul_I _).le⟩
  change RCLike.re (∫ h : ℝ, Complex.exp ((((m:ℝ)*h:ℝ):ℂ)*Complex.I)*(w h:ℂ)) = _
  rw [←integral_re hi]
  apply integral_congr_ae (ae_of_all _ fun h => ?_)
  change (Complex.exp ((((m:ℝ)*h:ℝ):ℂ)*Complex.I) * (w h:ℂ)).re = w h * cos ((m:ℝ)*h)
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re,mul_comm]

/-- The translation-invariant charged return can be integrated first. The
identity uses its actual mass and requires only an integrable length density. -/
theorem wilson_length_high_frequency {w : ℝ → ℝ} (hw : Integrable w) :
    Tendsto (fun m : ℤ => (m:ℝ)^2*wilsonLengthResponse w m) cofinite (𝓝 (2*∫ h, w h)) := by
  have hlim := (tendsto_const_nhds (x := ∫ h, w h)).sub (cosine_integral_limit hw)
  have h := hlim.const_mul 2
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with m hm
  exact (wilson_length_spectrum hw hm).symm

end UV
