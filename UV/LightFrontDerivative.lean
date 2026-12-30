import UV.LocalFinishPort
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Angular mean of the commutator. The polar cosine in three dimensions
has normalized element du/2. The factor two in i(W−W⁻) cancels that half.
All bounds use just finiteness of the spectral mass. -/
noncomputable section
namespace UV.PortLightFront
open Real MeasureTheory Set Filter
open scoped Topology

theorem angular_wave (a b : ℝ) :
    (∫ u in (-1:ℝ)..1,sin (a-b*u))=2*sin a*sinc b := by
  by_cases hb : b=0
  · norm_num [hb]
  have hd (x : ℝ) : HasDerivAt (fun u => cos (a-b*u)/b) (sin (a-b*x)) x := by
    convert ((((hasDerivAt_id' x).const_mul b).const_sub a).cos.div_const b) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x => sin (a-b*x))).intervalIntegrable ..)]
  simp only [mul_one,mul_neg,sub_neg_eq_add,cos_sub,cos_add,sinc_of_ne_zero hb]
  ring

theorem radial_wave (k r : ℝ) :
    HasDerivAt (fun z => z*sinc (z*k)) (cos (r*k)) r := by
  by_cases hk : k=0
  · simpa [hk] using hasDerivAt_id' r
  have he (z : ℝ) : z*sinc (z*k)=sin (z*k)/k := by
    by_cases hz : z=0
    · simp [hz]
    rw [sinc_of_ne_zero (mul_ne_zero hz hk)]
    field_simp
  simp_rw [he]
  convert (((hasDerivAt_id' r).mul_const k).sin.div_const k) using 1
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
def mean (E K : Ω → ℝ) (t r : ℝ) :=
  ∫ ω, (∫ u in (-1:ℝ)..1,sin (E ω*t-r*K ω*u)) ∂μ

variable [IsFiniteMeasure μ] {E K : Ω → ℝ}

theorem radial_derivative (hE : Measurable E) (hK : Measurable K) (t r : ℝ) :
    HasDerivAt (fun z => z*mean μ E K t z) (2*∫ ω,sin (E ω*t)*cos (r*K ω) ∂μ) r := by
  let F := fun z ω => 2*sin (E ω*t)*(z*sinc (z*K ω))
  let G := fun z ω => 2*sin (E ω*t)*cos (z*K ω)
  have hF (z : ℝ) : AEStronglyMeasurable (F z) μ := by
    apply Measurable.aestronglyMeasurable
    unfold F;fun_prop
  have hi : Integrable (F r) μ := by
    refine (integrable_const (2*|r|)).mono' (hF _) ?_
    filter_upwards with ω
    rw [norm_eq_abs]
    simp only [F,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)) (by positivity) (by norm_num)
  have hg : AEStronglyMeasurable (G r) μ := by
    apply Measurable.aestronglyMeasurable
    unfold G;fun_prop
  have hd : ∀ᵐ ω ∂μ, ∀ z ∈ Metric.ball r 1, ‖G z ω‖ ≤ (2:ℝ) := by
    filter_upwards with ω
    intro z _
    simp only [G,norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))
  have hg' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (bound:=fun _ => 2) (x₀:=r)
    (by norm_num : (0:ℝ)<1) (.of_forall hF) hi hg hd (integrable_const _)
    (ae_of_all μ (fun ω z _ => (radial_wave (K ω) z).const_mul (2*sin (E ω*t))))).2
  have hm (z : ℝ) : z*mean μ E K t z = ∫ ω,F z ω ∂μ := by
    unfold mean
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    rw [angular_wave]
    unfold F
    ring
  simp_rw [hm]
  rw [←integral_const_mul]
  simpa only [G,mul_assoc] using hg'

/-- Fubini in polar cosine coordinates for a finite source.
No inverse power of the momentum magnitude is needed here. -/
theorem average_angular (hE : Measurable E) (hK : Measurable K) (t r : ℝ) :
    mean μ E K t r =
      ∫ u in Ioc (-1:ℝ) 1,(∫ ω,sin (E ω*t-r*K ω*u) ∂μ) := by
  let F := fun ω u => sin (E ω*t-r*K ω*u)
  let ν := (volume : Measure ℝ).restrict (Ioc (-1:ℝ) 1)
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry F
      fun_prop
    · filter_upwards with w
      rw [norm_eq_abs]
      exact abs_sin_le_one _
  unfold mean
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  exact integral_integral_swap hi

end UV.PortLightFront
