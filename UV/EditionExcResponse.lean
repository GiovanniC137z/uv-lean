import UV.EditionExcPinned
import UV.EditionExcChord

/-! The pinned transverse current in a real unit frame of the sector
plane. Use the independent transverse isonormal integral conditionally
on the fourth bridge. This conditional Wiener representation is the
one for zero cross variation of the two bridge components. -/
noncomputable section
namespace UV.ExcResponse
open MeasureTheory Set Real ProbabilityTheory UV.SlabPhoton UV.ExcPinned UV.ExcChord UV.LateFinish
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I : Type} (B : HilbertBasis I ℝ Space)

def increments (μ : Measure Ω) (b : Ω → ℝ → ℝ) (T : ℝ) :=
  ∀ u ∈ Ioc (0:ℝ) 1, ∀ v ∈ Ioc (0:ℝ) 1, μ.map (fun w => b w u - b w v) =
    gaussianReal 0 (2*T*|u-v| *(1-|u-v|)).toNNReal

def width (μ : Measure Ω) {b : Ω → ℝ → ℝ} (hb : Measurable (Function.uncurry b))
    (T ω : ℝ) :=
  ∫ w, ∫ z, ‖current B T (fun u => ω*b w u)
      (measurable_const.mul (hb.comp (measurable_const.prodMk measurable_id))) z‖^2 ∂white I ∂μ

theorem conditional {b : Ω → ℝ → ℝ} (hb : Measurable (Function.uncurry b))
    {T : ℝ} (ht : 0<T) (hd : increments μ b T) (ω : ℝ) :
    width B μ hb T ω = 2*T*(1-∫ t in (0:ℝ)..1, ExcChord.chord T (ω^2) t) := by
  have hm : Measurable (fun p : Ω × (ℝ × ℝ) => phase ω b p.1 p.2.1 p.2.2) := by
    have m₁ : Measurable (fun p : Ω × (ℝ × ℝ) => b p.1 p.2.1) :=
      hb.comp (measurable_fst.prodMk measurable_snd.fst)
    have m₂ : Measurable (fun p : Ω × (ℝ × ℝ) => b p.1 p.2.2) :=
      hb.comp (measurable_fst.prodMk measurable_snd.snd)
    exact (measurable_const.mul (m₁.sub m₂)).cos
  have hi : Integrable (fun p : Ω × (ℝ × ℝ) => phase ω b p.1 p.2.1 p.2.2)
      (μ.prod (time.prod time)) := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with p
    exact abs_cos_le_one _
  have i : Integrable (fun w => ∫ u, ∫ v, phase ω b w u v ∂time ∂time) μ := by
    apply hi.integral_prod_left.congr
    filter_upwards [hi.prod_right_ae] with w hw using integral_prod _ hw
  trans ∫ w, 2*T*(1 - ∫ u, ∫ v, phase ω b w u v ∂time ∂time) ∂μ
  · apply integral_congr_ae
    filter_upwards with w
    rw [current_width B ht]
    simp only [phase,mul_sub]
  rw [integral_const_mul,integral_sub (integrable_const _) i,phase_integral hb ht hd]
  simp

def gammaHalf (s T : ℝ) := √(s/4)/√π * T^((1/2:ℝ)-1)*exp (-(s/4*T))

theorem gamma_probability {s : ℝ} (hs : 0<s) :
    (∫ T in Ioi (0:ℝ), gammaHalf s T) = 1 := by
  simp only [gammaHalf,mul_assoc]
  rw [integral_const_mul,integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity),
    Gamma_one_half_eq,one_div,inv_rpow (by positivity),←sqrt_eq_rpow]
  field_simp

def kernel (s X T t : ℝ) := T^((3/2:ℝ)-1)*exp (-((s/4+X*t*(1-t))*T))

theorem kernel_int {s X : ℝ} (hs : 0<s) (hx : 0≤X) :
    Integrable (Function.uncurry (kernel s X))
      ((volume.restrict (Ioi (0:ℝ))).prod time) := by
  have hi : IntegrableOn (fun t : ℝ => t^((3/2:ℝ)-1)*exp (-(s/4*t))) (Ioi 0) := by
    simpa only [rpow_one,neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (3/2:ℝ)-1) (b := s/4)
        (by norm_num) le_rfl (by positivity)
  apply (hi.mul_prod (integrable_const (μ:=time) (1:ℝ))).mono' (by
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry kernel
    fun_prop)
  have hm : ∀ᵐ p ∂(volume.restrict (Ioi (0:ℝ))).prod time, p.1 ∈ Ioi (0:ℝ) ∧ p.2 ∈ Ioc (0:ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae (p:=fun p : ℝ × ℝ => p.1 ∈ Ioi (0:ℝ) ∧ p.2 ∈ Ioc (0:ℝ) 1) (measurableSet_Ioi.prod measurableSet_Ioc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards [show ∀ᵐ u ∂time, u∈Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with u hu using ⟨ht,hu⟩
  filter_upwards [hm] with p h
  obtain ⟨hp,ht⟩ := h
  have ht' : 0<p.2 := ht.1
  have ht'' : 0≤1-p.2 := sub_nonneg.mpr ht.2
  change 0<p.1 at hp
  dsimp only [Function.uncurry,kernel]
  rw [Real.norm_of_nonneg (by positivity),mul_one]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

theorem raised_int {s X : ℝ} (hs : 0<s) (hx : 0≤X) :
    (∫ T in Ioi (0:ℝ), ∫ t, kernel s X T t ∂time) = raised (3/2) s X := by
  rw [integral_integral_swap (kernel_int hs hx),raised,intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem response {s : ℝ} (hs : 0<s) (b : ℝ → Ω → ℝ → ℝ)
    (hb : ∀ T, Measurable (Function.uncurry (b T)))
    (hd : ∀ T, 0<T → increments μ (b T) T) (ω : ℝ) :
    (∫ T in Ioi (0:ℝ), gammaHalf s T * width B μ (hb T) T ω) =
      4/s*(ω^2/(ω^2+s)) := by
  have hi (X : ℝ) (hx : 0≤X) : IntegrableOn (fun T => ∫ t, kernel s X T t ∂time) (Ioi 0) := (kernel_int hs hx).integral_prod_left
  rw [←excursion_response hs (sq_nonneg ω),←raised_int hs le_rfl,←raised_int hs (sq_nonneg ω),
    ←integral_sub (hi 0 le_rfl) (hi (ω^2) (sq_nonneg ω)),
    ←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro T ht
  change 0<T at ht
  dsimp only
  have h (t : ℝ) : kernel s (ω^2) T t =
      T^((3/2:ℝ)-1)*exp (-(s/4*T))*ExcChord.chord T (ω^2) t := by
    rw [kernel,ExcChord.chord,mul_assoc (T^((3/2:ℝ)-1)),←exp_add]
    congr 2
    ring
  have p : T^((3/2:ℝ)-1)=T^((1/2:ℝ)-1)*T := by
    rw [←rpow_add_one ht.ne']
    norm_num
  rw [conditional B (hb T) ht (hd _ ht),intervalIntegral.integral_of_le zero_le_one]
  simp_rw [h]
  rw [integral_const_mul]
  simp only [kernel,zero_mul,add_zero,integral_const,show time.real univ = 1 by simp,
    one_smul,p,gammaHalf]
  change _ = 2*√(s/4)/√π*(T^((1/2:ℝ)-1)*T*exp (-(s/4*T)) -
    T^((1/2:ℝ)-1)*T*exp (-(s/4*T)) * ∫ t in Ioc (0:ℝ) 1, ExcChord.chord T (ω^2) t)
  ring

end UV.ExcResponse
