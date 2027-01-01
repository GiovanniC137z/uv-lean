import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-! Temporal Wilson marks on a continuously turning path. The axial coordinate
may have an arbitrary null set of critical times. No finite partition into
monotonic pieces and no nonzero lower bound on the axial speed is needed. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal FourierTransform
namespace UV.AngularWilson

variable {T : ℝ} {x v : ℝ → ℝ}

private theorem sign_neighborhood (u : ℝ → ℝ) {y : ℝ}
    (hc : ContinuousAt u y) (hn : u y ≠ 0) :
    ∃ s ∈ 𝓝 y, (∀ t ∈ s, 0 < u t) ∨ (∀ t ∈ s, u t < 0) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨_,hc (Iio_mem_nhds h),Or.inr fun _ ht => ht⟩
  · exact ⟨_,hc (Ioi_mem_nhds h),Or.inl fun _ ht => ht⟩

/-- Only the regular points of the path matter for the pullback of a null set. -/
theorem regular_null (hc : Continuous x) (hd : ContinuousOn (deriv x) (Ioo 0 T))
    {s : Set ℝ} (hs : MeasurableSet s) (hn : volume s = 0) :
    volume {h ∈ Ioo 0 T | x h ∈ s ∧ deriv x h ≠ 0} = 0 := by
  let B := {h ∈ Ioo 0 T | x h ∈ s ∧ deriv x h ≠ 0}
  have hB : MeasurableSet B := measurableSet_Ioo.inter
    ((hc.measurable hs).inter ((measurable_deriv x) (measurableSet_singleton (0:ℝ)).compl))
  apply measure_null_of_locally_null
  rintro y ⟨hy,_,hyn⟩
  obtain ⟨s',hy',hsg⟩ := sign_neighborhood (deriv x) (hd.continuousAt (isOpen_Ioo.mem_nhds hy)) hyn
  obtain ⟨a,b,hyab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hy'
  have hj : InjOn x (Ioo a b) := by
    rcases hsg with h | h
    · exact (strictMonoOn_of_deriv_pos (convex_Ioo a b) hc.continuousOn
        (fun z hz => h _ (hsub (interior_subset hz)))).injOn
    · exact (strictAntiOn_of_deriv_neg (convex_Ioo a b) hc.continuousOn
        (fun z hz => h _ (hsub (interior_subset hz)))).injOn
  let A := Ioo a b ∩ B
  have hA : MeasurableSet A := measurableSet_Ioo.inter hB
  refine ⟨A, by rw [show A = B ∩ Ioo a b from inter_comm ..]; exact inter_mem_nhdsWithin _ (isOpen_Ioo.mem_nhds hyab), ?_⟩
  have hnA : volume (x '' A) = 0 :=
    measure_mono_null (image_subset_iff.mpr (fun _ h => h.2.2.1)) hn
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hA
    (fun _ hz => (differentiableAt_of_deriv_ne_zero hz.2.2.2).hasDerivAt.hasDerivWithinAt)
    (hj.mono inter_subset_left) (fun _ => 1)
  simp only [setLIntegral_one, hnA, mul_one] at h
  have hz := (lintegral_eq_zero_iff ((continuous_abs.measurable.comp (measurable_deriv x)).ennreal_ofReal)).mp h.symm
  rw [← Measure.restrict_eq_zero]
  apply ae_eq_bot.mp
  rw [← eventually_false_iff_eq_bot]
  filter_upwards [hz, ae_restrict_mem hA] with u hu hAu
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hAu.2.2.2)).ne' hu

theorem axial_map_ac (hc : Continuous x) (hd : ContinuousOn (deriv x) (Ioo 0 T))
    (hn : ∀ᵐ u ∂volume.restrict (Ioo 0 T), deriv x u ≠ 0) :
    Measure.map x (volume.restrict (Ioo 0 T)) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
  rw [Measure.map_apply hc.measurable hs, measure_eq_zero_iff_ae_notMem]
  filter_upwards [hn, ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (regular_null hc hd hs hs0))] with u hu hit hz
  exact fun hm => hz ⟨hit,hm,hu⟩

def mode (ω z : ℝ) : ℂ := Complex.exp (↑(ω*z) * Complex.I)

theorem ac_decay (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≪ volume) :
    Tendsto (fun ω => ∫ z, mode ω z ∂ν) (cocompact ℝ) (𝓝 0) := by
  let a : ℝ := -(2*π)⁻¹
  have ha : a≠0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hlim := (Real.zero_at_infty_fourierIntegral
    (fun z => ((ν.rnDeriv volume z).toReal:ℂ))).comp (tendsto_cocompact_mul_right₀ ha)
  apply hlim.congr fun ω => ?_
  dsimp only [Function.comp_apply]
  rw [Real.fourierIntegral_real_eq_integral_exp_smul, ←integral_rnDeriv_smul hν]
  have hz (z : ℝ) : -2*π*z*(ω*a)=ω*z := by dsimp [a]; field_simp
  simp_rw [hz,smul_eq_mul,Complex.real_smul,mode,mul_comm]


def mark (T : ℝ) (x v : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ h in Ioo 0 T, (v h : ℂ) * mode ω (x h)

private theorem decay_unsigned (hac : Measure.map x (volume.restrict (Ioo 0 T)) ≪ volume)
    (hc : Continuous x) (hv : Measurable v)
    (hi : IntegrableOn v (Ioo 0 T)) (hp : ∀ y, 0 ≤ v y) :
    Tendsto (mark T x v) (cocompact ℝ) (𝓝 0) := by
  let μ := volume.restrict (Ioo 0 T)
  let ρ := μ.withDensity (fun t => ENNReal.ofReal (v t))
  have hv' : (∫⁻ h, ENNReal.ofReal (v h) ∂μ) ≠ ⊤ := by
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
    exact ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ρ := isFiniteMeasure_withDensity hv'
  have ha : Measure.map x ρ ≪ volume :=
    ((withDensity_absolutelyContinuous _ _).map hc.measurable).trans hac
  apply (ac_decay _ ha).congr
  intro w
  rw [integral_map hc.measurable.aemeasurable ((show Continuous (mode w) from by
    unfold mode; fun_prop).aestronglyMeasurable)]
  rw [integral_withDensity_eq_integral_toReal_smul hv.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (hp _),Complex.real_smul]
  rfl

theorem mark_decay (hc : Continuous x) (hd : ContinuousOn (deriv x) (Ioo 0 T))
    (hn : ∀ᵐ u ∂volume.restrict (Ioo 0 T), deriv x u ≠ 0)
    (hv : Measurable v) (hi : IntegrableOn v (Ioo 0 T)) :
    Tendsto (mark T x v) (cocompact ℝ) (𝓝 0) := by
  have ha := axial_map_ac hc hd hn
  have hp := decay_unsigned ha hc (hv.sup measurable_const) hi.pos_part
    (fun t => le_max_right (v t) 0)
  have hm := decay_unsigned ha hc (hv.neg.sup measurable_const) hi.neg.pos_part
    (fun t => le_max_right (-v t) 0)
  have hl := hp.sub hm
  rw [sub_zero] at hl
  apply hl.congr
  intro w
  have hint (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo 0 T)) :
      IntegrableOn (fun h => (f h : ℂ) * mode w (x h)) (Ioo 0 T) := by
    simp_rw [mul_comm _ (mode w _)]
    exact hf.ofReal.bdd_mul (f := fun h => mode w (x h)) (by
      apply Continuous.aestronglyMeasurable; unfold mode; fun_prop)
        ⟨1,fun _ => (Complex.norm_exp_ofReal_mul_I _).le⟩
  unfold mark
  rw [← integral_sub (hint _ hi.pos_part) (hint (fun a => max (-v a) 0) hi.neg.pos_part)]
  apply integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [← sub_mul, ← Complex.ofReal_sub]
  rw [show max (v t) 0 - max (-v t) 0 = v t by grind]


variable {Ω : Type*} [MeasurableSpace Ω]

/-- The finite-time marginals of a bridge are absolutely continuous with respect
to the base measure. The equator has zero base measure. Fubini converts these
one-time statements into pathwise decay, without assuming pathwise decay or
absolute continuity of the time pushforward. -/
theorem bridge_mark_decay {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Ω) [SFinite ρ] (ν : Measure Z) (E : Set Z) (hE : ν E = 0)
    (z : Ω → ℝ → Z) (hzm : ∀ h ∈ Ioo 0 T, Measurable (fun w => z w h))
    (hbridge : ∀ h ∈ Ioo 0 T, Measure.map (fun w => z w h) ρ ≪ ν)
    (X V : Ω → ℝ → ℝ)
    (hjoint : Measurable (fun wh : Ω × ℝ => deriv (X wh.1) wh.2))
    (heq : ∀ᵐ w ∂ρ, ∀ h ∈ Ioo 0 T, deriv (X w) h = 0 → z w h ∈ E)
    (hpath : ∀ᵐ w ∂ρ, Continuous (X w) ∧ ContinuousOn (deriv (X w)) (Ioo 0 T) ∧
       Measurable (V w) ∧ IntegrableOn (V w) (Ioo 0 T)) :
    ∀ᵐ w ∂ρ, Tendsto (mark T (X w) (V w)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨B,hsub,hB,hB0⟩ := exists_measurable_superset_of_null hE
  have hreg : ∀ᵐ w ∂ρ, ∀ᵐ h ∂volume.restrict (Ioo 0 T), deriv (X w) h ≠ 0 := by
    apply (Measure.ae_ae_comm (p := fun w h => deriv (X w) h ≠ 0)
      (hjoint (measurableSet_singleton (0:ℝ)).compl)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    have hn := hbridge h hh hB0
    rw [Measure.map_apply (hzm h hh) hB,measure_eq_zero_iff_ae_notMem] at hn
    filter_upwards [hn,heq] with w hw hwe using fun h0 => hw (hsub (hwe h hh h0))
  filter_upwards [hreg,hpath] with w hn hp using mark_decay hp.1 hp.2.1 hn hp.2.2.1 hp.2.2.2

theorem mark_bound (hT : 0 ≤ T) (hv : ∀ h ∈ Ioo 0 T, |v h| ≤ 1) (ω : ℝ) :
    ‖mark T x v ω‖ ≤ T := by
  have hb : ∀ᵐ h ∂volume.restrict (Ioo 0 T), ‖(v h : ℂ) * mode ω (x h)‖ ≤ (1:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mode,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hv h hh
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) hb).trans_eq ?_
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT]

end UV.AngularWilson
