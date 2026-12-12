import UV.LocalFinishRectangle
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Identification of the two slot moments with derivatives of the
displacement characteristic. P and Q are the two momentum contractions
with the same displacement and x,y its tested coordinates. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def ph (p : ℝ) := Complex.exp ((p:ℂ)*Complex.I)

theorem phase_mark (g : Ω → ℂ) (P x : Ω → ℝ)
    (mg : Measurable g) (mp : Measurable P) (mx : Measurable x)
    {M L : ℝ} (bg : ∀ᵐ a ∂μ, ‖g a‖≤M) (bx : ∀ᵐ a ∂μ, |x a|≤L) :
    deriv (fun t : ℝ => ∫ a,g a*ph (P a+t*x a) ∂μ) 0 =
      ∫ a,g a*((x a:ℂ)*Complex.I)*ph (P a) ∂μ := by
  let F := fun (t : ℝ) a => g a*ph (P a+t*x a)
  let H := fun (t : ℝ) a => g a*((x a:ℂ)*Complex.I)*ph (P a+t*x a)
  have hm (t) : Measurable (F t) := by unfold F ph; fun_prop
  have hi : Integrable (F 0) μ := by
    apply (integrable_const M).mono' (hm _).aestronglyMeasurable
    filter_upwards [bg] with a h
    simpa [F,ph,Complex.norm_exp_ofReal_mul_I] using h
  have bound : ∀ᵐ a ∂μ,∀ t ∈ Metric.ball (0:ℝ) 1, ‖H t a‖≤M*L := by
    filter_upwards [bg,bx] with a hg hx
    intro t _
    simp only [H,ph,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hg hx (abs_nonneg _) ((norm_nonneg _).trans hg)
  have dh (a t) : HasDerivAt (fun t => F t a) (H t a) t := by
    have h := (((((hasDerivAt_id' (t:ℂ)).mul_const (x a:ℂ)).const_add
      (P a:ℂ)).mul_const Complex.I).cexp.comp_ofReal).const_mul (g a)
    unfold F H ph
    push_cast
    convert h using 1
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=H)
    (bound:=fun _ => M*L) (by norm_num : (0:ℝ)<1)
    (.of_forall fun t => (hm t).aestronglyMeasurable) hi
    (by apply Measurable.aestronglyMeasurable; unfold H ph; fun_prop)
    bound (integrable_const _) (.of_forall fun a t _ => dh a t)).2.deriv
  simpa [F,H] using hd

def phaseHess (P x y : Ω → ℝ) :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => ∫ a, ph (P a+s*y a+t*x a) ∂μ) 0) 0

theorem phase_hessian (P x y : Ω → ℝ)
    (mp : Measurable P) (mx : Measurable x) (my : Measurable y)
    {L : ℝ} (bx : ∀ᵐ a ∂μ, |x a|≤L) (by' : ∀ᵐ a ∂μ, |y a|≤L) :
    -(phaseHess μ P x y) = ∫ a,(x a:ℂ)*y a*ph (P a) ∂μ := by
  have e (s : ℝ) :
      deriv (fun t : ℝ => ∫ a,ph (P a+s*y a+t*x a) ∂μ) 0 =
        ∫ a, (x a:ℂ)*Complex.I*ph (P a+s*y a) ∂μ := by
    simpa only [one_mul] using phase_mark μ (fun _ => 1)
      (fun a => P a+s*y a) x measurable_const (by fun_prop) mx
      (.of_forall (fun _ => le_rfl)) bx
  have b : ∀ᵐ a ∂μ,‖(x a:ℂ)*Complex.I‖≤L := by simpa using bx
  unfold phaseHess
  simp_rw [e]
  rw [phase_mark μ _ P y (by fun_prop) mp my b by',←integral_neg]
  apply integral_congr_ae
  exact .of_forall fun a => by
    dsimp only
    rw [mul_mul_mul_comm _ Complex.I,Complex.I_mul_I]
    ring

theorem rect_hessian (P Q x y : Ω → ℝ)
    (mp : Measurable P) (mq : Measurable Q) (mx : Measurable x) (my : Measurable y)
    {L : ℝ} (bx : ∀ᵐ a ∂μ, |x a|≤L) (by' : ∀ᵐ a ∂μ, |y a|≤L) :
    -(∫ u in (0:ℝ)..1,phaseHess μ (fun a => P a+u*Q a) x y) =
    ∫ a,(x a:ℂ)*y a*(ph (P a)*intervalPhase (Q a)) ∂μ := by
  let f := fun (u : ℝ) a => (x a:ℂ)*y a*ph (P a+u*Q a)
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 1)).prod μ) := by
    apply (integrable_const (L*L)).mono'
    · apply Measurable.aestronglyMeasurable;unfold Function.uncurry f ph;fun_prop
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae bx,Measure.quasiMeasurePreserving_snd.ae by'] with p hx hy
    simp only [Function.uncurry,f,ph,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [intervalIntegral.integral_of_le zero_le_one,←integral_neg]
  have h (u : ℝ) : -(phaseHess μ (fun a => P a+u*Q a) x y)=∫ a,f u a ∂μ :=
    phase_hessian μ _ x y (by fun_prop) mx my bx by'
  simp_rw [h]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with a
  have eq (u : ℝ) : f u a = (x a:ℂ)*y a*(ph (P a)*Complex.exp (u*(Complex.I*(Q a:ℂ)))) := by
    unfold f ph;push_cast;rw [←Complex.exp_add];ring_nf
  simp_rw [eq,integral_const_mul]
  rw [intervalPhase,intervalIntegral.integral_of_le zero_le_one]

end UV.LocalLaws
