import UV.EditionOrdered

/-! The ordered trace formula with a finite trace measure (total mass d).
The strict survival function at an exit atom takes the right-hand value. -/
noncomputable section
namespace UV.EditionOrdered
open Matrix Filter MeasureTheory Set Real
open scoped Matrix.Norms.Elementwise Topology ENNReal

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem tail_right (x : ℝ) : ContinuousWithinAt (fun y => μ.real (Ioi y)) (Ici x) x := by
  let f (y : ℝ) := (Ioi y).indicator (fun _ => (1:ℝ))
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=𝓝[≥] x)
    (F:=f) (f:=f x) (fun _ => (1:ℝ))
    (Eventually.of_forall fun y => (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable)
    (Eventually.of_forall fun y => Eventually.of_forall fun t => by
      simp [f,indicator]; split <;> simp) (integrable_const _)
    (Eventually.of_forall fun t => by
      apply tendsto_const_nhds.congr'
      by_cases h : x < t
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
        simp [f,h,show y < t from hy]
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simp [f,h,not_lt.mpr ((le_of_not_gt h).trans hy)])
  simpa only [f,integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one] using h

def k (z v : ℝ) := μ.real (Ioi v) * (1/(z+v))

theorem k_meas (z : ℝ) : Measurable (k μ z) := by
  have h : Antitone (fun v : ℝ => μ.real (Ioi v)) :=
    fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)
  exact h.measurable.mul (by fun_prop)

theorem rescale {a z : ℝ} (ha : 0<a) (hz : 0<z)
    (hp : ∀ᵐ T ∂μ,0≤T) (hi : Integrable (fun T => log (1+T/a)) μ) :
    Integrable (fun T => log (1+T/z)) μ := by
  apply (hi.add (integrable_const (log (1+a/z)))).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [hp] with T ht
  simp only [Pi.add_apply, Real.norm_eq_abs,abs_of_nonneg
    (log_nonneg (show 1 ≤ 1 + T/z by simp; positivity))]
  rw [←log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  field_simp
  nlinarith [mul_nonneg ht hz.le]

-- Finite-measure form of the scalar stopping calculation. The trace
-- measure need not have mass one, even when E is normalized.
private theorem survival (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v in Ioi (0:ℝ), μ (Ioi v)*f v) =
    ∫⁻ T, (∫⁻ v in Ioo 0 T,f v) ∂μ := by
  let g := fun (p : ℝ × ℝ) => {q : ℝ × ℝ | q.1<q.2}.indicator
    (fun q => f q.1) p
  have hg : Measurable g := (hf.comp measurable_fst).indicator
    (measurableSet_lt measurable_fst measurable_snd)
  trans ∫⁻ v in Ioi (0:ℝ),∫⁻ T,g (v,T) ∂μ
  · apply lintegral_congr; intro v
    change _ = ∫⁻ T, (Ioi v).indicator (fun _ => f v) T ∂μ
    rw [lintegral_indicator measurableSet_Ioi,setLIntegral_const,mul_comm]
  rw [lintegral_lintegral_swap (f := fun v T => g (v,T)) hg.aemeasurable]
  apply lintegral_congr; intro T
  change (∫⁻ v in Ioi (0:ℝ), (Iio T).indicator f v) = _
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio]
private theorem survival_avg {f : ℝ → ℝ} (mf : Measurable f)
    (hf : ∀ v, 0≤v → 0≤f v) (cf : ContinuousOn f (Ici 0))
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hp : ∀ᵐ T ∂μ,0≤T) :
    (∫⁻ v in Ioi (0:ℝ), μ (Ioi v)*ENNReal.ofReal (f v)) =
    ∫⁻ T,ENNReal.ofReal (∫ v in (0:ℝ)..T,f v) ∂μ := by
  rw [survival μ _ mf.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [hp] with T hT
  have hi : IntegrableOn f (Ioo 0 T) :=
    (cf.mono Icc_subset_Ici_self |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le hT,←setIntegral_congr_set Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact hf v hv.1.le

theorem kernel_integral {a z : ℝ} (ha : 0<a) (hz : 0<z)
    (hp : ∀ᵐ T ∂μ,0≤T) (hi : Integrable (fun T => log (1+T/a)) μ) :
    IntegrableOn (k μ z) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ), k μ z v) = ∫ T, log (1+T/z) ∂μ := by
  have pos : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] k μ z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact mul_nonneg measureReal_nonneg (one_div_nonneg.mpr (add_nonneg hz.le (le_of_lt hv)))
  have nn : 0 ≤ᵐ[μ] (fun T => log (1+T/z)) := by
    filter_upwards [hp] with T ht
    exact log_nonneg (le_add_of_nonneg_right (by positivity))
  have e : (∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (k μ z v)) =
      ENNReal.ofReal (∫ T, log (1+T/z) ∂μ) := by
    simp only [k,ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal (measure_ne_top μ _)]
    rw [ofReal_integral_eq_lintegral_ofReal (rescale μ ha hz hp hi) nn]
    refine (survival_avg (f:= fun v => 1/(z+v)) (by fun_prop)
      (fun v hv => by positivity) ?_ μ hp).trans ?_
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun v hv =>
        (add_pos_of_pos_of_nonneg hz hv).ne'
    apply lintegral_congr_ae
    filter_upwards [hp] with T hT
    rw [intervalIntegral.integral_comp_add_left (fun v => 1/v), add_zero,
      integral_one_div_of_pos hz (by positivity),add_div,div_self hz.ne']
  constructor
  · apply (lintegral_ofReal_ne_top_iff_integrable (k_meas μ z).aestronglyMeasurable pos).mp
    rw [e]
    exact ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae pos (k_meas μ z).aestronglyMeasurable,e,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae nn)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- Closed response of the ordered transport on a positive slot.
μ is tr E. The path and its limit are the preceding transport data.
No simultaneous diagonalisation or diffuseness hypothesis is used. -/
theorem ordered_trace {a z : ℝ} (ha : 0<a) (hz : 0<z)
    (hp : ∀ᵐ T ∂μ,0≤T) (hi : Integrable (fun T => log (1+T/a)) μ)
    (A b : ℝ → M) (L : M)
    (surv : ∀ v, 0 ≤ v → (b v).trace = (μ.real (Ioi v) : ℂ))
    (init : A 0 = 1) (hc : ContinuousOn A (Ici 0))
    (evol : ∀ v, 0 ≤ v → HasDerivWithinAt A
      (((-1/(4*(z+v)):ℝ) • b v) * A v) (Ici v) v)
    (hl : Tendsto A atTop (𝓝 L)) :
    let V := Lᴴ * L
    V.det = (Real.exp (-(∫ v in Ioi (0:ℝ), (b v).trace.re/(z+v))/2) : ℂ) ∧
    -log V.det.re = (∫ v in Ioi (0:ℝ), (b v).trace.re/(z+v))/2 ∧
    -log V.det.re = (∫ T, log (1+T/z) ∂μ)/2 := by
  obtain ⟨ki,ke⟩ := kernel_integral μ ha hz hp hi
  have he : (∫ v in Ioi (0:ℝ), (b v).trace.re/(z+v)) =
      ∫ v in Ioi (0:ℝ), k μ z v := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    dsimp only
    rw [surv v (le_of_lt hv),Complex.ofReal_re,k,mul_one_div]
  have d := limit_det A (fun v => (-1/(4*(z+v)):ℝ) • b v) (fun v => k μ z v/4)
    init hc evol (by
      intro v hv
      dsimp only
      rw [trace_smul,surv v hv,Complex.real_smul,k]
      push_cast
      rw [div_eq_mul_inv,mul_inv]
      ring) (ki.div_const 4) ((k_meas μ z).div_const 4) (by
        intro v hv
        exact ((tail_right μ v).mul (continuousWithinAt_const.div
          (continuousWithinAt_const.add continuousWithinAt_id)
          (add_pos_of_pos_of_nonneg hz hv).ne')).div_const 4) hl
  dsimp only
  rw [he,det_mul,det_conjTranspose,d,integral_div]
  have hs (r : ℝ) : star (r:ℂ) = (r:ℂ) := Complex.conj_ofReal _
  simp only [hs,←Complex.ofReal_mul,
    ←Real.exp_add,Complex.ofReal_re,Real.log_exp,ke]
  constructor
  · congr 2
    ring
  · constructor <;> ring

end UV.EditionOrdered
