import UV.FurtherShellBoundary
import UV.ResumeSpectrumMeasure

/-! Pullback of the vacuum boundary spectral measure to both oriented GT
frequency sheets at fixed spatial momentum. -/
noncomputable section
open MeasureTheory Set Filter UV.RevisionSpectrum
open scoped Topology ENNReal
namespace UV.BoundaryNoise

/-- The two simple real roots of p²−κ²=s carry the absolute Jacobian. -/
def frequencyShellPair (κ : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  let ω := Real.sqrt (κ^2+s)
  (f ω + f (-ω)) / (2*ω)

/-- Boundary continuum density, extended by zero at and below threshold. -/
def continuumDensity (β b M₂ w : ℝ) : ℝ :=
  if M₂ < w then bulkBoundaryDensity β (Real.sqrt (w-M₂)) (b-w) else 0

private theorem continuous_density (β : ℝ) {b M₂ : ℝ} (hb : b < M₂) :
    Continuous (continuumDensity β b M₂) := by
  let ρ := fun w => bulkBoundaryDensity β (Real.sqrt (w-M₂)) (b-max M₂ w)
  have he : continuumDensity β b M₂ = ρ := by
    funext w
    by_cases h : M₂ < w
    · simp [continuumDensity,ρ,h,max_eq_right h.le]
    · simp [continuumDensity,ρ,h,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)),
        bulkBoundaryDensity]
  rw [he]
  unfold ρ bulkBoundaryDensity
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro w
  have hn : b-max M₂ w ≠ 0 := (sub_neg.mpr (hb.trans_le (le_max_left ..))).ne
  exact mul_ne_zero Real.pi_ne_zero ((add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)).ne')

private theorem below_support {β b M₂ : ℝ} (hβ : 0<β) (hb : b<M₂) :
    ∀ᵐ s ∂resumeBulkBoundaryMeasure β b M₂, b ≤ s := by
  unfold resumeBulkBoundaryMeasure
  rw [ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Ici).mpr (bulkPole_unique hβ hb).1.le) _
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hb.le.trans hs.le

private theorem shell_pair_integrable {β b M₂ : ℝ} (hβ : 0<β) (hb₀ : 0<b) (hb : b<M₂)
    (κ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hcompact : HasCompactSupport f) :
    Integrable (frequencyShellPair κ f) (resumeBulkBoundaryMeasure β b M₂) := by
  letI := resumeBulkBoundaryMeasure_probability hβ hb
  obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hcompact
  have hmeas : Measurable (frequencyShellPair κ f) := by
    unfold frequencyShellPair
    fun_prop
  apply Integrable.of_bound hmeas.aestronglyMeasurable (C/Real.sqrt b)
  filter_upwards [below_support hβ hb] with s hbs
  let ω := Real.sqrt (κ^2+s)
  have hω : Real.sqrt b ≤ ω := Real.sqrt_le_sqrt (by linarith [sq_nonneg κ])
  have hω₀ : 0 < ω := (Real.sqrt_pos.mpr hb₀).trans_le hω
  change ‖(f ω + f (-ω)) / (2*ω)‖ ≤ C / Real.sqrt b
  rw [norm_div,Real.norm_of_nonneg (mul_nonneg (by norm_num) hω₀.le)]
  calc
    _ ≤ (C+C)/(2*ω) := div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (hC _) (hC _))) (by positivity)
    _ = C / ω := by ring
    _ ≤ _ := div_le_div_of_nonneg_left ((norm_nonneg (f 0)).trans (hC 0)) (Real.sqrt_pos.mpr hb₀) hω

/-- The continuum pushforward cancels the two-root Jacobian against
ds=2|pγ| d|pγ|. Both signs of the physical GT frequency remain present. -/
theorem frequency_continuum_coarea (β : ℝ) {b M₂ : ℝ} (hb₀ : 0<b) (hb : b<M₂)
    (κ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hcompact : HasCompactSupport f) :
    (∫ s in Ioi M₂, bulkBoundaryDensity β (Real.sqrt (s-M₂)) (b-s) * frequencyShellPair κ f s) =
      ∫ p, continuumDensity β b M₂ (p^2-κ^2) * f p := by
  let g (s : ℝ) := continuumDensity β b M₂ s * frequencyShellPair κ f s
  let v (p : ℝ) := continuumDensity β b M₂ (p^2-κ^2) * f p
  have hi : Integrable v := (((continuous_density β hb).comp (by fun_prop :
    Continuous (fun p : ℝ => p^2-κ^2))).mul hf).integrable_of_hasCompactSupport hcompact.mul_left
  have he : (∫ s in Ioi M₂, bulkBoundaryDensity β (Real.sqrt (s-M₂)) (b-s) * frequencyShellPair κ f s) =
      ∫ s, g s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi M₂) (f := g)
      (fun s hs => by simp [g,continuumDensity,show ¬ M₂ < s from hs])]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    simp [g,continuumDensity,show M₂<s from hs]
  have hchange := SectorPlane.positive_ray_shell_change κ g
  have hne : ∀ s ∉ Ioi (-(κ^2)), g s = 0 := by
    intro s hs
    have hneg : s ≤ -(κ^2) := le_of_not_gt hs
    simp [g,continuumDensity,show ¬M₂<s by linarith [sq_nonneg κ]]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hne] at hchange
  rw [he,←hchange,← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hi,compl_Ioi,
    ← neg_zero,← integral_comp_neg_Ioi,neg_zero]
  rw [← integral_add hi.integrableOn hi.comp_neg.integrableOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p hp
  have hp₀ : 0 < p := hp
  dsimp [g,v,frequencyShellPair]
  rw [show κ^2+(p^2-κ^2)=p^2 by ring, Real.sqrt_sq hp₀.le, neg_sq]
  field_simp [hp₀.ne']

/-- The shell Jacobian is recovered from the approximate delta of its
real defining function, also for tests meeting zero GT frequency. -/
theorem frequency_shell_delta_limit (κ : ℝ) {s : ℝ} (hs : 0 < κ^2+s)
    {f : ℝ → ℝ} (hf : Continuous f) (hcompact : HasCompactSupport f) :
    Tendsto (fun h : ℝ => ∫ p : ℝ, SectorPlane.polePoisson h (p^2-κ^2-s) * f p)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * frequencyShellPair κ f s)) := by
  let ω := Real.sqrt (κ^2+s)
  have hω : 0 < ω := Real.sqrt_pos.mpr hs
  have harg (p : ℝ) : p^2-κ^2-s = p^2-ω^2 := by rw [show ω^2 = _ from Real.sq_sqrt hs.le]; ring
  obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hcompact
  have hi := hf.integrable_of_hasCompactSupport hcompact (μ := volume)
  have h₁ := SectorPlane.positive_ray_shell_poisson_limit hω hf C hC hi.integrableOn
  have h₂ := SectorPlane.positive_ray_shell_poisson_limit hω (hf.comp continuous_neg) C
    (fun p => hC (-p)) hi.comp_neg.integrableOn
  have H := h₁.add h₂
  have he : Real.pi * (f ω / (2*ω)) + Real.pi * (f (-ω) / (2*ω)) =
      Real.pi * frequencyShellPair κ f s := by unfold frequencyShellPair; dsimp [ω]; ring
  simp only [Function.comp_apply] at H
  rw [he] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h := hh
  have hP : Continuous (fun p : ℝ => SectorPlane.polePoisson h (p^2-ω^2)) := by
    unfold SectorPlane.polePoisson
    apply Continuous.div continuous_const (by fun_prop)
    intro p
    positivity
  have hI : Integrable (fun p : ℝ => SectorPlane.polePoisson h (p^2-ω^2) * f p) :=
    (hP.mul hf).integrable_of_hasCompactSupport hcompact.mul_left
  simp only [harg]
  rw [← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hI, compl_Ioi,
    ← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
  simp only [neg_sq]

/-- Exact symmetrized vacuum noise on the two GT frequency sheets.
The spectral input is the normalized boundary measure constructed from
the fixed normal block. Here κ can be taken to be the spatial norm. -/
theorem frequency_shell_coarea {β b M₂ : ℝ} (hβ : 0<β) (hb₀ : 0<b) (hb : b<M₂)
    (κ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hcompact : HasCompactSupport f) :
    Real.pi * (∫ s, frequencyShellPair κ f s ∂resumeBulkBoundaryMeasure β b M₂) =
      Real.pi * bulkResidue β b M₂ * frequencyShellPair κ f (bulkPole β b M₂) +
        ∫ p : ℝ, (Real.pi * continuumDensity β b M₂ (p^2-κ^2)) * f p := by
  obtain ⟨ha,hc⟩ := integrable_add_measure.mp (shell_pair_integrable hβ hb₀ hb κ hf hcompact)
  unfold resumeBulkBoundaryMeasure
  rw [integral_add_measure ha hc, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (bulkResidue_positive hβ hb).le,
    integral_withDensity_eq_integral_toReal_smul (by unfold bulkBoundaryDensity; fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hρ (s : ℝ) : 0 ≤ bulkBoundaryDensity β (Real.sqrt (s-M₂)) (b-s) := by
    unfold bulkBoundaryDensity
    positivity
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hρ _)]
  rw [frequency_continuum_coarea β hb₀ hb κ hf hcompact, mul_add, ← mul_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only; ring)

end UV.BoundaryNoise
