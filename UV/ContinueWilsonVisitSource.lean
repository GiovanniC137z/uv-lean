import UV.ContinueWilsonVisitChargedTrace
import UV.ContinueWilsonVisitResponse

/-! The first displaced trace for both directed shifts and its charged
length measure in the one-visit photon response. -/

noncomputable section
open Real MeasureTheory Set Finset
open scoped ENNReal
open UV.ExtendCurvaturePotential
namespace UV

theorem wilson_charged_inverse_multiplier (z : ℝ) (hz : 0≤z) :
    (∫ t in Ioi (0:ℝ), t*exp (-t)*exp (-t*z)) = 1/(1+z)^2 := by
  have hh := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) (show 0<1+z by linarith)
  norm_num [Real.rpow_two,Real.Gamma_one] at hh
  calc
    _ = ∫ t in Ioi (0:ℝ), t*exp (-((1+z)*t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      rw [mul_assoc,←exp_add]
      congr 2
      ring
    _ = _ := by simpa only [one_div,inv_pow] using hh

theorem wilson_displaced_even (h : ℝ) : wilsonDisplacedKernel (-h) = wilsonDisplacedKernel h := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [wilson_axis_heat_fourier ht,mul_neg,cos_neg]

/-- Complete first trace before taking photon derivatives. The sum retains
the scalar spin contribution from both orientations and its m+4w divisor. -/
theorem wilson_first_trace_orientations (m w : ℝ) (h : Fin 4 → ℝ) (F : Fin 4 → Bool → Torus → ℂ) :
    let s := fun b : Bool => if b then (1:ℝ) else -1
    (∑ j, ∑ b : Bool, ((m+4*w : ℝ):ℂ)⁻¹ * (wilsonVisitSpin j (s b) (h j) w).trace *
      ∫ t in Ioi (0:ℝ), (t*exp (-t):ℝ) * wilsonShiftedHeatTrace t (F j b) j (s b*h j)) =
      ∑ j, ∑ b : Bool, ((wilsonDisplacedKernel (h j)/(m+4*w):ℝ):ℂ) *
        (wilsonVisitSpin j (s b) (h j) w).trace * ∫ x, F j b x ∂normalizedTorusVolume := by
  intro s
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro b _
  rw [wilson_first_displaced_trace,Complex.ofReal_div]
  have he : wilsonDisplacedKernel (s b*h j)=wilsonDisplacedKernel (h j) := by
    cases b <;> simp [s,wilson_displaced_even]
  rw [he]
  ring

def wilsonChargedLength (u : ℝ → ℝ) (h : ℝ) := u h * wilsonDisplacedKernel h

/-- Integrable positive length density from the computed periodic inverse
kernel and the declared smooth probability density on [1,2]. -/
theorem wilson_charged_length {u : ℝ → ℝ} (hu : Integrable u) (hu0 : ∀ h, 0≤u h)
    (hs : ∀ h, h∉Icc (1:ℝ) 2 → u h = 0) (hM : 0<∫ h, u h) :
    Integrable (wilsonChargedLength u) ∧ (∀ h, 0≤wilsonChargedLength u h) ∧
    (∀ h, h∉Icc (1:ℝ) 2 → wilsonChargedLength u h=0) ∧ 0<∫ h, wilsonChargedLength u h := by
  obtain ⟨C,hC⟩ := wilson_displaced_bounded
  have hCn : 0 ≤ C := (norm_nonneg _).trans (hC 1 ⟨le_rfl,by norm_num⟩)
  have hi : Integrable (wilsonChargedLength u) := by
    apply (hu.norm.mul_const C).mono' (hu.aestronglyMeasurable.mul wilson_displaced_measurable.aestronglyMeasurable)
    apply ae_of_all
    intro h
    change ‖u h*wilsonDisplacedKernel h‖ ≤ ‖u h‖*C
    by_cases hI : h∈Icc (1:ℝ) 2
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC h hI) (norm_nonneg _)
    · simp [hs h hI]
  have hn (h : ℝ) : 0≤wilsonChargedLength u h := by
    by_cases hI : h∈Icc (1:ℝ) 2
    · exact mul_nonneg (hu0 h) (wilson_displaced_positive hI).le
    · simp [wilsonChargedLength,hs h hI]
  refine ⟨hi,hn,fun h hI => by simp [wilsonChargedLength,hs h hI],lt_of_le_of_ne (integral_nonneg hn) ?_⟩
  intro he
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hi).mp he.symm
  have huu : u =ᵐ[volume] 0 := by
    filter_upwards [hzero] with h hh
    by_cases hI : h∈Icc (1:ℝ) 2
    · exact (mul_eq_zero.mp hh).resolve_right (wilson_displaced_positive hI).ne'
    · exact hs h hI
  rw [integral_congr_ae huu] at hM
  simp at hM

def wilsonChargedLengthMeasure (u : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun h => ENNReal.ofReal (wilsonChargedLength u h))

theorem wilson_charged_length_mass {u : ℝ → ℝ} (hu : Integrable u) (hu0 : ∀ h, 0≤u h)
    (hs : ∀ h, h∉Icc (1:ℝ) 2 → u h = 0) (hM : 0<∫ h, u h) :
    IsFiniteMeasure (wilsonChargedLengthMeasure u) ∧
    wilsonChargedLengthMeasure u (Icc 1 2) = ENNReal.ofReal (∫ h, wilsonChargedLength u h) ∧
    0 < wilsonChargedLengthMeasure u (Icc 1 2) := by
  obtain ⟨hi,hn,hout,hpos⟩ := wilson_charged_length hu hu0 hs hM
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)
  have hmass : wilsonChargedLengthMeasure u univ = ENNReal.ofReal (∫ h, wilsonChargedLength u h) := by
    rw [wilsonChargedLengthMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←he]
  have hrestriction : wilsonChargedLengthMeasure u (Icc 1 2) = wilsonChargedLengthMeasure u univ := by
    rw [wilsonChargedLengthMeasure,withDensity_apply _ measurableSet_Icc,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,←lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro h
    by_cases hh : h∈Icc (1:ℝ) 2
    · exact indicator_of_mem hh _
    · simp [hh,hout h hh]
  exact ⟨⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩,hrestriction.trans hmass,
    (hrestriction.trans hmass).symm ▸ ENNReal.ofReal_pos.mpr hpos⟩

theorem wilson_source_one_visit_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ → ℝ}
    (hu : Integrable u) (hu0 : ∀ h, 0≤u h) (hs : ∀ h, h∉Icc (1:ℝ) 2 → u h=0) (hM : 0<∫ h, u h)
    {n : ℕ} (hn : 0<n) {σ : ℝ} (hσ : |σ|=1) (j : Fin 4) {pStar : Fin 4 → ℤ} (hp : pStar j=0) :
    (∫⁻ L in Ici (0:ℝ), wilsonOneVisitResponse (wilsonChargedLengthMeasure u) n L σ j pStar ∂μ) < ∞ ↔
      μ {0}=0 ∧ (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-(n:ℝ)/2)) ∂μ) < ∞ := by
  obtain ⟨hfin,_,hpos⟩ := wilson_charged_length_mass hu hu0 hs hM
  letI := hfin
  exact wilson_one_visit_depth_iff μ _ hpos.ne' hn hσ j hp

end UV
