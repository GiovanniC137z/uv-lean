import UV.MovingIntervalFourier
import UV.ContinueOpeningCoordinateCalc
import Mathlib.MeasureTheory.Integral.Pi

/-! Fourier closure of the two ends of a charged time trace in one
intrinsic carrier variable. Time amplitudes may be merely measurable. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ComplexConjugate ComplexInnerProductSpace
namespace UV.MovingChargedDepth

private theorem phase_linear (a b : ℝ) (hab : a<b) (f g : ℝ → ℂ)
    (hf : Measurable f) (hg : Measurable g) (M N : ℝ) (hM : ∀ t, ‖f t‖≤M) (hN : ∀ t, ‖g t‖≤N)
    (c : ℂ) (ν : ℝ) : intervalAmplitude a b (fun t => f t+c*g t) ν =
      intervalAmplitude a b f ν+c*intervalAmplitude a b g ν := by
  let μ := volume.restrict (Ioc a b)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hi (f : ℝ → ℂ) (hf : Measurable f) (M : ℝ) (hM : ∀ t, ‖f t‖≤M) :
      Integrable (fun t => f t*UV.openingFourierWave ν t) μ :=
    Integrable.of_bound (hf.mul (UV.opening_fourier_wave_continuous _).measurable).aestronglyMeasurable M
      (ae_of_all _ fun t => by rw [norm_mul,UV.opening_fourier_wave_norm,mul_one]; exact hM t)
  simp only [intervalAmplitude,intervalIntegral.integral_of_le hab.le,add_mul,mul_assoc]
  change (∫ x, f x*UV.openingFourierWave ν x + c*(g x*UV.openingFourierWave ν x) ∂μ)=_
  rw [integral_add (hi _ hf _ hM) ((hi _ hg _ hN).const_mul c),integral_const_mul]

private theorem polarized {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x y : E) (X Y : F) (A : ℝ)
    (hy : ‖Y‖^2=A*‖y‖^2) (h : ∀ c : ℂ, ‖X+c • Y‖^2=A*‖x+c • y‖^2) :
    inner ℂ X Y=(A:ℂ)*inner ℂ x y := by
  have hx := h 0
  simp only [zero_smul,add_zero] at hx
  have h1 := h 1
  simp only [one_smul,norm_add_sq (𝕜 := ℂ)] at h1
  have h2 := h Complex.I
  simp only [norm_add_sq (𝕜 := ℂ),inner_smul_right,norm_smul,Complex.norm_I,one_mul] at h2
  change ‖X‖^2+2*(Complex.I*inner ℂ X Y).re+‖Y‖^2=A*(‖x‖^2+2*(Complex.I*inner ℂ x y).re+‖y‖^2) at h2
  simp only [Complex.I_mul_re] at h2
  change ‖X‖^2+2*(inner ℂ X Y).re+‖Y‖^2=A*(‖x‖^2+2*(inner ℂ x y).re+‖y‖^2) at h1
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]; linarith only [hx,hy,h1]
  · rw [Complex.im_ofReal_mul]; linarith only [hx,hy,h2]

private theorem paired_parseval {a b : ℝ} (hab : a<b) (f g : ℝ → ℂ)
    (hf : Measurable f) (hg : Measurable g) (M N : ℝ) (hM : ∀ t, ‖f t‖≤M) (hN : ∀ t, ‖g t‖≤N) :
    (∫ ν, conj (intervalAmplitude a b f ν)*intervalAmplitude a b g ν) =
      ((2*π:ℝ):ℂ)*(∫ t in Ioc a b, conj (f t)*g t) := by
  let μ := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let J := intervalAmplitude a b
  have ofT (f : ℝ → ℂ) (hf : Measurable f) (M : ℝ) (hM : ∀ t, ‖f t‖≤M) : MemLp f 2 μ :=
    MemLp.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)
  have ofF (f : ℝ → ℂ) (hf : Measurable f) (M : ℝ) (hM : ∀ t, ‖f t‖≤M) : MemLp (J f) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (amplitude_measurable _ _ _ hf).aestronglyMeasurable).mpr (interval_parseval hab _ hf M hM).1
  let u := (ofT f hf M hM).toLp f
  let v := (ofT g hg N hN).toLp g
  let U := (ofF f hf M hM).toLp (J f)
  let V := (ofF g hg N hN).toLp (J g)
  have hu := (ofT f hf M hM).coeFn_toLp
  have hv := (ofT g hg N hN).coeFn_toLp
  have hU := (ofF f hf M hM).coeFn_toLp
  have hV := (ofF g hg N hN).coeFn_toLp
  have norms (w : ℝ → ℂ) (hw : Measurable w) (D : ℝ) (hD : ∀ t, ‖w t‖≤D)
      (z : Lp ℂ 2 μ) (Z : Lp ℂ 2 volume) (hz : ⇑z =ᵐ[μ] w) (hZ : ⇑Z =ᵐ[volume] J w) :
      ‖Z‖^2=(2*π)*‖z‖^2 := by
    rw [UV.opening_l2_norm_square volume Z,UV.opening_l2_norm_square μ z,
      integral_congr_ae (hZ.mono fun _ e => congrArg (fun p : ℂ => ‖p‖^2) e),
      integral_congr_ae (hz.mono fun _ e => congrArg (fun p : ℂ => ‖p‖^2) e)]
    exact (interval_parseval hab _ hw D hD).2
  have hP := polarized u v U V (2*π) (norms g hg N hN v V hv hV) (by
    intro c
    apply norms (fun t => f t+c*g t) (hf.add (measurable_const.mul hg)) (M+‖c‖*N)
      (fun t => (norm_add_le ..).trans (add_le_add (hM _) (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hN t) (norm_nonneg _))))
    · filter_upwards [Lp.coeFn_add u (c • v),Lp.coeFn_smul c v,hu,hv] with t h1 h2 h3 h4
      change u t=_ at h3; change v t=_ at h4
      simp only [h1,Pi.add_apply,h2,Pi.smul_apply,h3,h4,smul_eq_mul]
    · filter_upwards [Lp.coeFn_add U (c • V),Lp.coeFn_smul c V,hU,hV] with t h1 h2 h3 h4
      change U t=J f t at h3; change V t=J g t at h4
      simp only [h1,Pi.add_apply,h2,Pi.smul_apply,h3,h4,smul_eq_mul]
      exact (phase_linear _ _ hab f g hf hg M N hM hN c t).symm)
  have pair {μ : Measure ℝ} (x y : Lp ℂ 2 μ) (f g : ℝ → ℂ) (hx : ⇑x =ᵐ[μ] f) (hy : ⇑y =ᵐ[μ] g) :
      inner ℂ x y=∫ t, conj (f t)*g t ∂μ := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [hx,hy] with t h₁ h₂
    rw [h₁,h₂,RCLike.inner_apply']
  rw [pair U V _ _ hU hV,pair u v _ _ hu hv] at hP
  exact hP

/-- Restoring equality of the end times by a single real carrier frequency
reproduces the original bilinear diagonal. Its absolute integral has the
sharp product-of-L²-norms bound, before any remaining times are integrated. -/
theorem charged_seam_trace {a b : ℝ} (hab : a<b) (f g : ℝ → ℂ)
    (hf : Measurable f) (hg : Measurable g) (M N : ℝ) (hM : ∀ t, ‖f t‖≤M) (hN : ∀ t, ‖g t‖≤N) :
    let K := fun ξ => intervalAmplitude a b f (-ξ)*intervalAmplitude a b g ξ
    Integrable K ∧ (∫ ξ, K ξ)=((2*π:ℝ):ℂ)*(∫ t in Ioc a b, f t*g t) ∧
    (∫ ξ, ‖K ξ‖)/(2*π) ≤ sqrt (∫ t in Ioc a b, ‖f t‖^2)*sqrt (∫ t in Ioc a b, ‖g t‖^2) := by
  intro K
  let q := fun t => conj (f t)
  have hq : Measurable q := Complex.continuous_conj.measurable.comp hf
  have hqn (t) : ‖q t‖=‖f t‖ := RCLike.norm_conj _
  have bq (t) : ‖q t‖≤M := (hqn t).le.trans (hM t)
  let U := intervalAmplitude a b q
  let V := intervalAmplitude a b g
  have hconj (ξ) : conj (U ξ)=intervalAmplitude a b f (-ξ) := by
    simp only [U,intervalAmplitude,intervalIntegral.integral_of_le hab.le,←integral_conj]
    apply integral_congr_ae
    filter_upwards with t
    simp only [q,map_mul,RCLike.conj_conj,UV.opening_fourier_wave_conj]
  have eqK (ξ) : K ξ=conj (U ξ)*V ξ := by rw [hconj]
  have eu := interval_parseval hab q hq M bq
  have ev := interval_parseval hab g hg N hN
  have hU : MemLp U 2 volume := (memLp_two_iff_integrable_sq_norm (amplitude_measurable _ _ _ hq).aestronglyMeasurable).mpr eu.1
  have hV : MemLp V 2 volume := (memLp_two_iff_integrable_sq_norm (amplitude_measurable _ _ _ hg).aestronglyMeasurable).mpr ev.1
  have hm : Measurable K := ((amplitude_measurable _ _ _ hf).comp measurable_neg).mul (amplitude_measurable _ _ _ hg)
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all volume fun ξ => norm_nonneg (U ξ)) (ae_of_all volume fun ξ => norm_nonneg (V ξ))
    (by simpa using hU.norm) (by simpa using hV.norm)
  simp only [rpow_two,←sqrt_eq_rpow] at H
  have normK (ξ) : ‖K ξ‖=‖U ξ‖*‖V ξ‖ := by rw [eqK,norm_mul,RCLike.norm_conj]
  have hmul : Integrable (fun ξ => ‖U ξ‖*‖V ξ‖) := hU.norm.integrable_mul hV.norm
  have hi : Integrable K := hmul.mono' hm.aestronglyMeasurable (ae_of_all _ fun ξ => (normK ξ).le)
  refine ⟨hi,?_,?_⟩
  · have e := paired_parseval hab q g hq hg M N bq hN
    simpa only [funext eqK,U,V,q,RCLike.conj_conj] using e
  · simp_rw [normK]
    apply (div_le_iff₀ (show 0<2*π by positivity)).mpr
    apply H.trans_eq
    change sqrt (∫ ξ, ‖intervalAmplitude a b q ξ‖^2)*sqrt (∫ ξ, ‖intervalAmplitude a b g ξ‖^2)=_
    simp only [eu.2,ev.2,hqn,sqrt_mul (show 0≤2*π by positivity)]
    linear_combination sqrt (∫ t in Ioc a b, ‖f t‖^2)*sqrt (∫ t in Ioc a b, ‖g t‖^2)*(sq_sqrt (show 0≤2*π by positivity))

/-- Each opened loop retains its own carrier frequency. The exact
trace and the absolute bound factor over all such variables at fixed
remaining parameters, including the empty collection. -/
theorem finite_charged_seams {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a<b)
    (f g : ι → ℝ → ℂ) (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (M N : ι → ℝ) (hM : ∀ i t, ‖f i t‖≤M i) (hN : ∀ i t, ‖g i t‖≤N i) :
    let K := fun i ξ => intervalAmplitude a b (f i) (-ξ)*intervalAmplitude a b (g i) ξ
    let F := fun ξ : ι → ℝ => ∏ i, K i (ξ i)
    Integrable F ∧
      (∫ ξ, F ξ)=∏ i, (((2*π:ℝ):ℂ)*(∫ t in Ioc a b, f i t*g i t)) ∧
      (∫ ξ, ‖F ξ‖) ≤ ∏ i, (2*π*(sqrt (∫ t in Ioc a b, ‖f i t‖^2)*sqrt (∫ t in Ioc a b, ‖g i t‖^2))) := by
  intro K F
  have h (i) := charged_seam_trace hab (f i) (g i) (hf i) (hg i) (M i) (N i) (hM i) (hN i)
  refine ⟨Integrable.fintype_prod (fun i => (h i).1),?_,?_⟩
  · change (∫ ξ : ι → ℝ, ∏ i,K i (ξ i))=_
    rw [integral_fintype_prod_volume_eq_prod K]
    exact Finset.prod_congr rfl (fun i _ => (h i).2.1)
  · simp only [F,norm_prod]
    rw [integral_fintype_prod_volume_eq_prod (fun i ξ => ‖K i ξ‖)]
    apply Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    intro i _
    simpa only [mul_comm (2*π)] using ((div_le_iff₀ (show 0<2*π by positivity)).mp (h i).2.2)

end UV.MovingChargedDepth
