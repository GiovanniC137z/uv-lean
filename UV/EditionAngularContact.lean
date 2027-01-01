import UV.EditionAngularResponse
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Polarize the real excursion weight into the cosine and sine channels of
two conjugate plane waves. No analytic continuation of a random exponential
to an unbounded complex source is needed. -/

noncomputable section
namespace UV.AngularWilson
open MeasureTheory Real Filter
open scoped Topology ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsFiniteMeasure ρ]

def channel (Y : Ω → ℝ) (e t u : ℝ) : ℝ := ∫ w, 1 - cos ((t+u) * (e * Y w)) ∂ρ

private theorem first {Y : Ω → ℝ} (hm : Measurable Y) (hi : Integrable Y ρ)
    (e u : ℝ) :
    HasDerivAt (fun t => channel ρ Y e t u)
      (∫ w, sin (u * (e * Y w)) * (e * Y w) ∂ρ) 0 := by
  let F (t : ℝ) (w : Ω) := 1 - cos ((t+u) * (e*Y w))
  let D (t : ℝ) (w : Ω) := sin ((t+u) * (e*Y w)) * (e*Y w)
  have hF (t : ℝ) : Measurable (F t) := by unfold F; fun_prop
  have hi0 : Integrable (F 0) ρ := by
    refine (integrable_const (2:ℝ)).mono' (hF _).aestronglyMeasurable ?_
    filter_upwards with w
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs,abs_one,Real.norm_eq_abs]
    linarith [abs_cos_le_one ((0+u)*(e*Y w))]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (x₀:=0) (μ:=ρ) (bound:=fun w => |e*Y w|) zero_lt_one
    (.of_forall fun t => (hF t).aestronglyMeasurable) hi0
    (by apply Measurable.aestronglyMeasurable; unfold D; fun_prop)
    (.of_forall fun w t _ => by
       simp only [D,Real.norm_eq_abs,abs_mul]
       exact mul_le_of_le_one_left (by positivity) (abs_sin_le_one _))
    (hi.const_mul e).abs
    (.of_forall fun w t _ => by
       simpa [F,D] using ((((hasDerivAt_id' t).add_const u).mul_const (e*Y w)).cos.const_sub 1))
  simpa only [D,zero_add] using h.2

private theorem channel_jet {Y : Ω → ℝ} (hm : Measurable Y) (hi : Integrable Y ρ)
    (hs : Integrable (fun w => (Y w)^2) ρ) (e : ℝ) :
    Jet (channel ρ Y e) 0 0 (e^2 * ∫ w, (Y w)^2 ∂ρ) := by
  have h1 : HasDerivAt (fun t => channel ρ Y e t 0) 0 0 := by
    simpa only [zero_mul,sin_zero,integral_zero] using first ρ hm hi e 0
  refine ⟨.of_forall fun u => (first ρ hm hi e u).differentiableAt,
    h1,by change HasDerivAt (fun t => channel ρ Y e 0 t) 0 0; simpa [channel] using h1, ?_⟩
  simp_rw [(first ρ hm hi e _).deriv]
  let F (u : ℝ) (w : Ω) := sin (u*(e*Y w)) * (e*Y w)
  let D (u : ℝ) (w : Ω) := cos (u*(e*Y w)) * (e*Y w)^2
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (x₀:=0) (μ:=ρ) (bound:=fun w => (e*Y w)^2) zero_lt_one
    (.of_forall fun _ => by apply Measurable.aestronglyMeasurable; unfold F; fun_prop)
    (by simp [F])
    (by apply Measurable.aestronglyMeasurable; unfold D; fun_prop)
    (.of_forall fun w t _ => by
       simp only [D,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (e*Y w))]
       exact mul_le_of_le_one_left (sq_nonneg _) (abs_cos_le_one _))
    (by simp_rw [mul_pow];exact hs.const_mul _)
    (.of_forall fun w t _ => by
      simpa [F,D,pow_two,mul_assoc] using (((hasDerivAt_id' t).mul_const (e*Y w)).sin.mul_const (e*Y w)))
  simpa only [F,D,zero_mul,cos_zero,one_mul,mul_pow,integral_const_mul] using h.2

/-- Real and imaginary probe quadratures, whose mixed Hessians add to the
response at conjugate momenta. The translation phase of a unit-modulus mark
disappears after polarization. -/
def contact (J : Ω → ℂ) (e t u : ℝ) :=
  channel ρ (fun w => (J w).re) e t u + channel ρ (fun w => (J w).im) e t u

theorem contact_jet (J : Ω → ℂ) (hm : Measurable J)
    (hi : Integrable (fun w => ‖J w‖^2) ρ) (e : ℝ) :
    Jet (contact ρ J e) 0 0 (e^2 * ∫ w, ‖J w‖^2 ∂ρ) := by
  have hiJ : Integrable J ρ := by
    apply ((integrable_const 1).add hi).mono' hm.aestronglyMeasurable
    filter_upwards with w
    dsimp
    nlinarith [sq_nonneg (‖J w‖-1)]
  have hRe : Integrable (fun w => (J w).re^2) ρ := by
    apply hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg (J w).im]
  have hIm : Integrable (fun w => (J w).im^2) ρ := by
    apply hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg (J w).re]
  have h := channel_jet ρ (by fun_prop) hiJ.re hRe e
  have g := channel_jet ρ (by fun_prop) hiJ.im hIm e
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [h.inner,g.inner] with u hu gu using hu.add gu
  · exact (h.dt.fun_add g.dt).congr_deriv (zero_add _)
  · exact (h.du.fun_add g.du).congr_deriv (zero_add _)
  · have he : (∫ w, ‖J w‖^2 ∂ρ) = (∫ w, (J w).re^2 ∂ρ) + (∫ w, (J w).im^2 ∂ρ) := by
      rw [← integral_add hRe hIm]
      simp_rw [Complex.sq_norm, Complex.normSq_apply,pow_two]
    rw [he,mul_add]
    apply (h.mixed.fun_add g.mixed).congr_of_eventuallyEq
    filter_upwards [h.inner,g.inner] with u hu gu using (hu.hasDerivAt.fun_add gu.hasDerivAt).deriv


variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open two-current difference computed directly for the polarized cosine
perturbation and any square-integrable complex loop mark. The sign of the
insertion rate is unrestricted. The free mass is fixed in the comparison. -/
theorem excursion_difference (J : Ω → ℂ) (hm : Measurable J)
    (hi : Integrable (fun w => ‖J w‖^2) ρ) (G : R) (rate e : ℝ)
    {W : ℝ → ℝ → R} {v w b : R} (hw0 : W 0 0 = 0) (hw : Jet W v w b)
    {L : ℝ → ℝ → R →L[ℝ] E} {l m n : R →L[ℝ] E} (hl : Jet L l m n) :
    mixed (fun t u => L t u (perturbed G (W t u + contact ρ J e t u • (rate • (1:R))))) -
      mixed (fun t u => L t u (perturbed G (W t u))) =
      (rate * e^2 * ∫ w, ‖J w‖^2 ∂ρ) • deriv (fun h : ℝ => L 0 0 (perturbed G (h • (1:R)))) 0 := by
  let V := fun t u => W t u + contact ρ J e t u • (rate • (1:R))
  have h := contact_jet ρ J hm hi e
  have hv0 : V 0 0 = 0 := by simp [V,hw0,contact,channel]
  apply open_contact G rate e _ hv0 hw0 _ hw hl
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [hw.inner,h.inner] with u hw' h' using
      (hw'.hasDerivAt.fun_add (h'.hasDerivAt.smul_const (rate • (1:R)))).differentiableAt
  · exact (hw.dt.fun_add (h.dt.smul_const (rate • (1:R)))).congr_deriv (by simp)
  · exact (hw.du.fun_add (h.du.smul_const (rate • (1:R)))).congr_deriv (by simp)
  · have hu := hw.mixed.fun_add (h.mixed.smul_const (rate • (1:R)))
    rw [smul_smul,mul_comm _ rate,← mul_assoc] at hu
    apply hu.congr_of_eventuallyEq
    filter_upwards [hw.inner,h.inner] with u hw' h' using
      (hw'.hasDerivAt.fun_add (h'.hasDerivAt.smul_const (rate • (1:R)))).deriv

end UV.AngularWilson
