import UV.HeatLinkMaxwellVacuum

/-! Uniform Maxwell Fourier bounds on the locked torus, using the
same common sample and the transverse projections on unit axes. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped ENNReal NNReal Topology Classical ContDiff
namespace UV.HeatLinkMaxwell


private theorem chord_convex {ι : Type} (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hs : Summable w) (p : ℕ) (t : Finset ι) :
    (1+∑ i ∈ t, w i*x i)^p ≤ (1+∑' i, w i)^p * (1+∑ i ∈ t, w i*(x i)^p) := by
  let A := 1+∑ i ∈ t, w i
  have ha : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hw i))
  have hp : 0 < A := zero_lt_one.trans_le ha
  have hn : A⁻¹ + ∑ i ∈ t, A⁻¹ * w i = 1 := by
    rw [← Finset.mul_sum]
    conv_lhs => lhs; rw [← mul_one A⁻¹]
    rw [← mul_add, inv_mul_cancel₀ hp.ne']
  have h := (convexOn_pow p).map_add_sum_le
    (fun i (_ : i ∈ t) => mul_nonneg (inv_nonneg.mpr hp.le) (hw i))
    hn (fun i _ => show x i ∈ Ici (0:ℝ) from hx i)
    (inv_nonneg.mpr hp.le) (show (1:ℝ) ∈ Ici 0 from (zero_le_one : (0:ℝ) ≤ 1))
  simp only [smul_eq_mul,one_pow, mul_assoc, ← Finset.mul_sum, ← mul_add,
    mul_pow, inv_pow] at h
  rw [← div_eq_inv_mul, ← div_eq_inv_mul] at h
  have h1 := (div_le_iff₀ (pow_pos hp p)).mp h
  have hn' : 0 ≤ 1+∑ i ∈ t, w i*(x i)^p :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hx i) _))
  rw [mul_comm]
  apply h1.trans
  exact mul_le_mul (div_le_self hn' ha)
    (pow_le_pow_left₀ hp.le (add_le_add_left (hs.sum_le_tsum t (fun i _ => hw i)) _) _)
    (pow_nonneg hp.le p) hn'

def chordSize (X : Sample) := 1+∑' i, rawWeight (sample X) i

theorem chordSize_one (X : Sample) : 1 ≤ chordSize X :=
  le_add_of_nonneg_right (tsum_nonneg fun i =>
    mul_nonneg (rawRegularization_nonneg i.1) (abs_nonneg _))

theorem chordSize_meas : Measurable chordSize := by
  apply measurable_const.add
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (ModeSlot 4)))
    (fun t => Finset.measurable_sum t (fun i _ => measurable_const.mul (sample_meas i).abs))
  exact tendsto_pi_nhds.mpr (fun X => (sample_summable X).hasSum)

/-- Finite Jensen inequalities, followed by monotone domination, give every
integer moment on one and the same probability space. -/
theorem chord_moments (p : ℕ) :
    Integrable (fun X => chordSize X ^ p) (commonGaussian 4) := by
  let w (i : ModeSlot 4) := rawRegularization i.1
  let f (i : ModeSlot 4) (X : Sample) := w i * |X i|^p
  have hw (i : ModeSlot 4) : 0 ≤ w i := rawRegularization_nonneg _
  have hs : Summable w := by
    apply (summable_prod_of_nonneg hw).2
    refine ⟨fun _ => summable_of_finite_support (Set.toFinite _), ?_⟩
    simp only [w, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    exact rawRegularization_summable.mul_left _
  have hn (i : ModeSlot 4) (X : Sample) : 0 ≤ f i X :=
    mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) _)
  have hbase : sourceGaussian (1/2 : ℝ) = sourceGaussianBase := by
    unfold sourceGaussian
    norm_num
  have hf : Integrable (fun x : ℝ => |x|^p) sourceGaussianBase := by
    simpa only [hbase, norm_pow, Real.norm_eq_abs] using
      (sourceGaussian_power_integrable (1/2) p).norm
  have he (i : ModeSlot 4) := measurePreserving_eval_infinitePi
    (μ := fun _ : ModeSlot 4 => sourceGaussianBase) i
  have hfi (i : ModeSlot 4) : Integrable (f i) (commonGaussian 4) :=
    ((he i).integrable_comp_of_integrable hf).const_mul _
  let m := ∫ x : ℝ, |x|^p ∂sourceGaussianBase
  have hm : 0 ≤ m := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hh (i : ModeSlot 4) :
      (∫⁻ X, ENNReal.ofReal (f i X) ∂commonGaussian 4) = ENNReal.ofReal (w i * m) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi i) (Eventually.of_forall (hn i))]
    dsimp only [f,m]
    rw [integral_const_mul,← (he i).map_eq,integral_map (he i).measurable.aemeasurable
      (by fun_prop : Measurable (fun x : ℝ => |x|^p)).aestronglyMeasurable]
    rfl
  let B := (1+∑' i, w i)^p
  have hb : 0 ≤ B := pow_nonneg (add_nonneg zero_le_one (tsum_nonneg hw)) _
  have hfin : (∫⁻ X, ENNReal.ofReal B * (1+∑' i, ENNReal.ofReal (f i X)) ∂commonGaussian 4) < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
      lintegral_const, measure_univ,one_mul,lintegral_tsum
        (fun i => (hfi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    simp_rw [hh]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hw i) hm) (hs.mul_right m)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩)
  refine ⟨(chordSize_meas.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun X =>
    pow_nonneg (zero_le_one.trans (chordSize_one X)) p)]
  apply lt_of_le_of_lt (lintegral_mono_ae _) hfin
  filter_upwards [regular_ae] with X hX
  apply le_of_tendsto (ENNReal.tendsto_ofReal
    (Tendsto.pow ((sample_summable X).hasSum.const_add 1) p))
  filter_upwards with t
  simp only [sample,if_pos hX]
  apply (ENNReal.ofReal_le_ofReal (chord_convex w (fun i => |X i|) hw
    (fun _ => abs_nonneg _) hs p t)).trans
  rw [ENNReal.ofReal_mul hb,ENNReal.ofReal_add zero_le_one
    (Finset.sum_nonneg fun i _ => hn i X),ENNReal.ofReal_one,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i X)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (ENNReal.sum_le_tsum t) _) bot_le

end UV.HeatLinkMaxwell
