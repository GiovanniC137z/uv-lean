import UV.ContinueSourceReviewClassicalFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Shared carrier motion. Fourier transform of the correlation of a centered response, allowing an arbitrary finite spectral measure above a positive gap. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CarrierResponse


variable {ν : Measure ℝ} [IsFiniteMeasure ν] {g : ℝ}
structure Above (ν : Measure ℝ) (g : ℝ) : Prop where
  pos : 0<g
  gap : ∀ᵐ x ∂ν, g≤x

def weight (x ω : ℝ) := 2*x/(x^2+ω^2)
def response (ν : Measure ℝ) (ω : ℝ) := ∫ x, weight x ω ∂ν
def connected (ν : Measure ℝ) (t : ℝ) := ∫ x, exp (-x*|t|) ∂ν

theorem domination (hg : 0<g) {x : ℝ} (hx : g≤x) (ω : ℝ) :
    0 < weight x ω ∧ weight x ω ≤ 2/g := by
  have h := hg.trans_le hx
  exact ⟨by unfold weight; positivity,(div_le_div_iff₀ (by positivity) hg).mpr <| by
    nlinarith [mul_le_mul_of_nonneg_right hx h.le,sq_nonneg ω]⟩

theorem Above.chi_continuous (h : Above ν g) : Continuous (response ν) := by
  have hg := h.pos
  apply continuous_of_dominated (F := fun ω x => weight x ω) _ _ (integrable_const (2/g))
  · filter_upwards [h.gap] with x hx
    have := hg.trans_le hx
    unfold weight
    fun_prop (disch := intro y; positivity)
  · intro ω; apply Measurable.aestronglyMeasurable; unfold weight; fun_prop
  intro ω
  filter_upwards [h.gap] with x hx
  rw [Real.norm_of_nonneg (domination hg hx ω).1.le]
  exact (domination hg hx ω).2

theorem Above.chi_positive (h : Above ν g) (ω : ℝ) (hn : ν≠0) : 0<response ν ω := by
  have hi : Integrable (fun x => weight x ω) ν := by
    apply (integrable_const (2/g)).mono' (by apply Measurable.aestronglyMeasurable; unfold weight; fun_prop)
    filter_upwards [h.gap] with x hx
    rw [Real.norm_of_nonneg (domination h.pos hx ω).1.le]
    exact (domination h.pos hx ω).2
  apply (integral_pos_iff_support_of_nonneg_ae (h.gap.mono
    (fun x hx => (domination h.pos hx ω).1.le)) hi).mpr
  rw [measure_congr (show Function.support (fun x => weight x ω) =ᵐ[ν] univ from by
    filter_upwards [h.gap] with x hx
    apply propext
    exact iff_of_true (domination h.pos hx ω).1.ne' (mem_univ x))]
  exact Measure.measure_univ_pos.mpr hn

theorem Above.chi_bound (h : Above ν g) (ω : ℝ) :
    ‖response ν ω‖ ≤ (ν.real univ)*(2/g) := by
  rw [mul_comm, response]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [h.gap] with x hx
  rw [Real.norm_of_nonneg (domination h.pos hx ω).1.le]
  exact (domination h.pos hx ω).2

theorem chi_zero (ν : Measure ℝ) : response ν 0 = 2*∫ x, x⁻¹ ∂ν := by
  rw [response,←integral_const_mul]
  congr 1
  funext x
  by_cases h : x=0
  · simp [h,weight]
  unfold weight
  field_simp
  ring

theorem Above.transform (h : Above ν g) (ω : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (Complex.I * ω * t) * (connected ν t : ℂ)) ∧
    (∫ t : ℝ, Complex.exp (Complex.I * ω * t) * (connected ν t : ℂ)) = (response ν ω : ℂ) := by
  have hi : Integrable (fun z : ℝ × ℝ => seaTimeWave z.1 ω z.2) (ν.prod volume) := by
    apply (integrable_prod_iff (by unfold seaTimeWave; fun_prop)).mpr
    refine ⟨h.gap.mono (fun x hx => (sea_time_wave_fourier (h.pos.trans_le hx) ω).1),?_⟩
    have hi0 : Integrable (fun x => 2/x) ν := by
      apply (integrable_const (2/g)).mono' (by fun_prop)
      filter_upwards [h.gap] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (h.pos.trans_le hx).le)]
      exact div_le_div_of_nonneg_left (by norm_num) h.pos hx
    exact hi0.congr <| h.gap.mono fun x hx => (sea_time_wave_mass (h.pos.trans_le hx) ω).symm
  have hmul (t : ℝ) : Complex.exp (Complex.I * ω * t) * (connected ν t : ℂ) =
      ∫ x,seaTimeWave x ω t ∂ν := by
    rw [connected,←integral_complex_ofReal,←integral_const_mul]
    congr 1
    funext x
    rw [Complex.ofReal_exp,←Complex.exp_add,seaTimeWave]
    push_cast
    rw [neg_mul,sub_eq_add_neg]
  simp_rw [hmul]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [integral_integral_swap (f:=fun t x => seaTimeWave x ω t) hi.swap,response,←integral_complex_ofReal]
  exact integral_congr_ae (h.gap.mono fun x hx => (sea_time_wave_fourier (h.pos.trans_le hx) ω).2)

end UV.CarrierResponse
