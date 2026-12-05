import UV.RevisionSourceGaussianMixture
import UV.RevisionSourceTransfer
import UV.ContinuationSectorPlane
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.Variance

/-! Joint field-depth cumulants and clustering for a measurable family of
conditional Gaussian fields, with the variance measured under the depth law. -/

noncomputable section

namespace UV.SharedDepthSource

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory NNReal ENNReal

variable {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]

private theorem positive_moment (w : Measure D) [IsProbabilityMeasure w]
    (κ : Kernel D Ω) [IsMarkovKernel κ] {F : D × Ω → ℝ} {g : D → ℝ}
    (hF : Measurable F) (hp : ∀ z, 0 ≤ F z) (hg : Integrable g w)
    (h : ∀ᵐ r ∂w, Integrable (fun ω => F (r, ω)) (κ r) ∧
      ∫ ω, F (r, ω) ∂κ r = g r) :
    Integrable F (w ⊗ₘ κ) ∧ ∫ z, F z ∂(w ⊗ₘ κ) = ∫ r, g r ∂w := by
  have hi : Integrable F (w ⊗ₘ κ) := by
    apply (Measure.integrable_compProd_iff hF.aestronglyMeasurable).2
    refine ⟨h.mono fun _ hr => hr.1, hg.congr ?_⟩
    filter_upwards [h] with r hr
    simpa only [Real.norm_of_nonneg (hp _)] using hr.2.symm
  exact ⟨hi, (Measure.integral_compProd hi).trans (integral_congr_ae (h.mono fun _ hr => hr.2))⟩

private theorem field_moments (w : Measure D) [IsProbabilityMeasure w]
    (κ : Kernel D Ω) [IsMarkovKernel κ] (X : D × Ω → ℝ) (v : D → ℝ)
    (hX : Measurable X) (hv : Integrable (fun r => v r ^ 2) w)
    (hlaw : ∀ᵐ r ∂w, 0 ≤ v r ∧ (κ r).map (fun ω => X (r, ω)) = sourceGaussian (v r)) :
    (Integrable (fun z => X z ^ 2) (w ⊗ₘ κ) ∧
       ∫ z, X z ^ 2 ∂(w ⊗ₘ κ) = ∫ r, v r ∂w) ∧
    (Integrable (fun z => X z ^ 4) (w ⊗ₘ κ) ∧
       ∫ z, X z ^ 4 ∂(w ⊗ₘ κ) = 3 * ∫ r, v r ^ 2 ∂w) := by
  have hm := hlaw.mono fun r hr => source_gaussian_observable_moments (κ r) _
    (hX.comp measurable_prodMk_left).aemeasurable hr.1 hr.2
  refine ⟨positive_moment w κ (hX.pow_const 2) (fun z => sq_nonneg _)
    (depth_variance_integrable w (hlaw.mono fun _ hr => hr.1) hv)
    (hm.mono fun _ hr => ⟨hr.1, hr.2.2.1⟩), ?_⟩
  simpa only [integral_const_mul] using positive_moment w κ
    (hX.pow_const 4) (fun _ => by positivity) (hv.const_mul 3)
    (hm.mono fun _ hr => ⟨hr.2.1, hr.2.2.2⟩)

/-- The fourth cumulant on the actual joint law with depth-dependent
field conditional measure. Its moments exist whenever the conditional
variance is square-integrable. -/
theorem fourth_cumulant (w : Measure D) [IsProbabilityMeasure w]
    (κ : Kernel D Ω) [IsMarkovKernel κ] (X : D × Ω → ℝ) (v : D → ℝ)
    (hX : Measurable X) (hv : Integrable (fun r => v r ^ 2) w)
    (hlaw : ∀ᵐ r ∂w, 0 ≤ v r ∧ (κ r).map (fun ω => X (r, ω)) = sourceGaussian (v r)) :
    (∫ z, X z ^ 4 ∂(w ⊗ₘ κ)) - 3 * (∫ z, X z ^ 2 ∂(w ⊗ₘ κ)) ^ 2 =
      3 * variance v w := by
  obtain ⟨⟨_, h₂⟩, _, h₄⟩ := field_moments w κ X v hX hv hlaw
  have hm := (depth_variance_integrable w (hlaw.mono fun _ hr => hr.1) hv).aestronglyMeasurable
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hm).2 hv), h₄, h₂]
  simp only [Pi.pow_apply]
  ring

/-- A positive depth variance excludes every centered Gaussian law for the
unconditional field on this test. -/
theorem marginal_not_gaussian (w : Measure D) [IsProbabilityMeasure w]
    (κ : Kernel D Ω) [IsMarkovKernel κ] (X : D × Ω → ℝ) (v : D → ℝ)
    (hX : Measurable X) (hv : Integrable (fun r => v r ^ 2) w)
    (hlaw : ∀ᵐ r ∂w, 0 ≤ v r ∧ (κ r).map (fun ω => X (r, ω)) = sourceGaussian (v r))
    (hpos : 0 < variance v w) {s : ℝ} (hs : 0 ≤ s) :
    (w ⊗ₘ κ).map X ≠ sourceGaussian s := by
  intro h
  obtain ⟨_, _, h₂, h₄⟩ := source_gaussian_observable_moments _ _ hX.aemeasurable hs h
  have H := fourth_cumulant w κ X v hX hv hlaw
  rw [h₂, h₄, sub_self] at H
  linarith

/-- Exact mixed-square covariance before passing to large separation.
The parameter c is the actual conditional two-point function by
`sourceGaussianPairLaw_mixed_moment`. -/
theorem square_covariance (w : Measure D) [IsProbabilityMeasure w]
    (κ : Kernel D Ω) [IsMarkovKernel κ] (X Y : D × Ω → ℝ) (v c : D → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hc : AEMeasurable c w)
    (hv : Integrable (fun r => v r ^ 2) w)
    (hlaw : ∀ᵐ r ∂w, sourceGaussianPairLaw (κ r) (fun ω => X (r,ω)) (fun ω => Y (r,ω)) (v r) (c r)) :
    covariance (fun z => X z ^ 2) (fun z => Y z ^ 2) (w ⊗ₘ κ) =
      2 * (∫ r, c r ^ 2 ∂w) + variance v w := by
  have hX := field_moments w κ X v hx hv (hlaw.mono fun _ hr => ⟨hr.1,hr.2.2.2.1⟩)
  have hY := field_moments w κ Y v hy hv (hlaw.mono fun _ hr => ⟨hr.1,hr.2.2.2.2.1⟩)
  have hcs : Integrable (fun r => c r ^ 2) w := by
    apply hv.mono' (hc.pow_const 2).aestronglyMeasurable
    filter_upwards [hlaw] with r hr
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (sourceGaussianPairLaw_abs_le (κ r) _ _ hr) 2
  have hxy := positive_moment w κ ((hx.pow_const 2).mul (hy.pow_const 2))
    (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hv.add (hcs.const_mul 2)) (by
      filter_upwards [hlaw] with r hr
      rcases hr with ⟨hv0,hp,hn,hxl,hyl,hpl,hnl⟩
      have hxm : AEMeasurable (fun ω => X (r, ω)) (κ r) := (hx.comp measurable_prodMk_left).aemeasurable (μ := κ r)
      have hym : AEMeasurable (fun ω => Y (r, ω)) (κ r) := (hy.comp measurable_prodMk_left).aemeasurable (μ := κ r)
      obtain ⟨_, hx4, _, hxm4⟩ := source_gaussian_observable_moments _ _ hxm hv0 hxl
      obtain ⟨_, hy4, _, hym4⟩ := source_gaussian_observable_moments _ _ hym hv0 hyl
      obtain ⟨_, hp4, _, hpm4⟩ := source_gaussian_observable_moments _ _ (hxm.add hym) hp hpl
      obtain ⟨_, hn4, _, hnm4⟩ := source_gaussian_observable_moments _ _ (hxm.sub hym) hn hnl
      refine ⟨((hx4.add hy4).const_mul (1/2 : ℝ)).mono'
        ((hxm.pow_const 2).mul (hym.pow_const 2)).aestronglyMeasurable ?_,
        square_wick_of_scalar_fourth_moments _ _ _ _ _ hx4 hy4 hp4 hn4 hxm4 hym4 hpm4 hnm4⟩
      filter_upwards with ω
      simp only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), Pi.add_apply]
      nlinarith [sq_nonneg (X (r,ω)^2 - Y (r,ω)^2)])
  have hmem (Z : D × Ω → ℝ) (hZ : Measurable Z) (hi : Integrable (fun z => Z z ^ 4) (w ⊗ₘ κ)) :
      MemLp (fun z => Z z ^ 2) 2 (w ⊗ₘ κ) := by
    apply (memLp_two_iff_integrable_sq (hZ.pow_const 2).aestronglyMeasurable).2
    simpa only [← pow_mul] using hi
  have hvm := (depth_variance_integrable w (hlaw.mono fun _ hr => hr.1) hv).aestronglyMeasurable
  rw [covariance_eq_sub (hmem X hx hX.2.1) (hmem Y hy hY.2.1), hX.1.2,hY.1.2,
    variance_eq_sub ((memLp_two_iff_integrable_sq hvm).2 hv)]
  have hpair := hxy.2
  simp only [Pi.add_apply] at hpair
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [hpair, integral_add hv (hcs.const_mul 2), integral_const_mul]
  ring

/-- Conditional clustering of the Gaussian pair leaves exactly the variance
of the shared variance under the physical depth law. -/
theorem cluster_limit {R : Type*} (l : Filter R) [l.IsCountablyGenerated]
    (w : Measure D) [IsProbabilityMeasure w] (κ : Kernel D Ω) [IsMarkovKernel κ]
    (X : D × Ω → ℝ) (Y : R → D × Ω → ℝ) (v : D → ℝ) (c : R → D → ℝ)
    (hx : Measurable X) (hy : ∀ R', Measurable (Y R')) (hc : ∀ R', AEMeasurable (c R') w)
    (hv : Integrable (fun r => v r ^ 2) w)
    (hlaw : ∀ R', ∀ᵐ r ∂w, sourceGaussianPairLaw (κ r)
      (fun ω => X (r,ω)) (fun ω => Y R' (r,ω)) (v r) (c R' r))
    (hlim : ∀ᵐ r ∂w, Tendsto (fun R' => c R' r) l (𝓝 0)) :
    Tendsto (fun R' => covariance (fun z => X z ^ 2) (fun z => Y R' z ^ 2) (w ⊗ₘ κ))
      l (𝓝 (variance v w)) := by
  have H := shared_depth_correlation_square_limit l w v c
    (Eventually.of_forall fun R' => (hc R').aestronglyMeasurable)
    (Eventually.of_forall fun R' => (hlaw R').mono fun r hr => sourceGaussianPairLaw_abs_le (κ r) _ _ hr)
    hv hlim
  exact (by simpa only [mul_zero,zero_add] using (H.const_mul 2).add_const (variance v w) :
    Tendsto (fun R' => 2 * (∫ r, c R' r ^ 2 ∂w) + variance v w) l (𝓝 (variance v w))).congr fun R' =>
    (square_covariance w κ X (Y R') v (c R') hx (hy R') (hc R') hv (hlaw R')).symm


/-- Lower covariance block of the flat massive free packet, tested against
its finite spectral measure in the nonnegative squared momentum. -/
def flatPacketVariance (ν : Measure ℝ≥0) (M m : ℝ) (r : ℝ≥0) : ℝ :=
  ∫ u, kernel (2 * r) M u / ((u : ℝ) + m ^ 2) ∂ν

/-- Pointwise flat Fourier covariance on the fixed Euclidean sector plane.
The Euclidean squared norm of the full locked GT momentum reduces to the
squared signed coefficient because the designated carrier has unit norm. -/
theorem flat_plane_multiplier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : SectorPlane.Plane E) (r M m k : ℝ) (p : SectorPlane.Spatial) :
    let u := ‖k • (d.Ghat : E)‖ ^ 2 + ‖p‖ ^ 2
    kernel r M u * (u + m^2)⁻¹ * kernel r M u =
      kernel (2*r) M (k^2 + ‖p‖^2) / (k^2 + ‖p‖^2 + m^2) := by
  dsimp only
  rw [norm_smul, d.Ghat.property, mul_one, Real.norm_eq_abs, sq_abs]
  exact flat_transferred_covariance _ _ _ _

theorem flat_packet_transfer (ν : Measure ℝ≥0) (M m : ℝ) (r : ℝ≥0) :
    (∫ u : ℝ≥0, kernel r M u * ((u : ℝ) + m ^ 2)⁻¹ * kernel r M u ∂ν) =
      flatPacketVariance ν M m r := by
  exact integral_congr_ae (Eventually.of_forall fun u => flat_transferred_covariance r M u m)

private theorem packet_weight_bounds {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) (r u : ℝ≥0) :
    0 ≤ kernel (2 * r) M u / ((u : ℝ) + m ^ 2) ∧
    kernel (2 * r) M u / ((u : ℝ) + m ^ 2) ≤ (m ^ 2)⁻¹ := by
  have hp : 0 < (u : ℝ) + m ^ 2 := by positivity
  refine ⟨div_nonneg (kernel_pos _ _ _).le hp.le, ?_⟩
  calc
    _ ≤ 1 / ((u : ℝ) + m ^ 2) := div_le_div_of_nonneg_right
      (kernel_le_one (by positivity) hM u.property) hp.le
    _ ≤ _ := by rw [one_div]; exact inv_anti₀ (sq_pos_of_pos hm) (le_add_of_nonneg_left u.property)

private theorem packet_weight_integrable (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) (r : ℝ≥0) :
    Integrable (fun u : ℝ≥0 => kernel (2 * r) M u / ((u : ℝ) + m^2)) ν := by
  apply Integrable.of_bound (C := (m ^ 2)⁻¹) (by
    exact (by unfold kernel depthProfile; fun_prop : Measurable
      (fun u : ℝ≥0 => kernel (2 * r) M u / ((u : ℝ) + m^2))).aestronglyMeasurable)
  exact Eventually.of_forall fun u => by
    obtain ⟨hp,hb⟩ := packet_weight_bounds hM hm r u
    simpa only [Real.norm_of_nonneg hp] using hb

/-- A packet with positive spectral mass off the transfer zero mode has
strictly decreasing conditional variance at every pair of depths. -/
theorem flat_packet_strict_decrease (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    (hn : ν (Ioi 0) ≠ 0) {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) :
    StrictAnti (flatPacketVariance ν M m) := by
  intro r s hrs
  let F (a u : ℝ≥0) := kernel (2 * a) M u / ((u : ℝ) + m^2)
  have hF (u : ℝ≥0) : F s u ≤ F r u := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply kernel_antitone_depth _ hM u.property
    exact mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ (s:ℝ) from hrs.le) (by norm_num)
  have hFs (u : ℝ≥0) (hu : 0 < u) : F s u < F r u := by
    have hprof : 0 < depthProfile M u := by
      unfold depthProfile
      have hsq := Real.sq_sqrt (show 0 ≤ (u : ℝ) + M^2 by positivity)
      have hs := Real.sqrt_nonneg ((u : ℝ) + M^2)
      have hu' : 0 < (u : ℝ) := hu
      nlinarith
    apply div_lt_div_of_pos_right _ (by positivity)
    apply Real.exp_lt_exp.mpr
    exact mul_lt_mul_of_pos_right (by linarith [show (r:ℝ) < (s:ℝ) from hrs]) hprof
  have hsup : Ioi (0 : ℝ≥0) ⊆ Function.support (fun u => F r u - F s u) :=
    fun u hu => sub_ne_zero.mpr (hFs u hu).ne'
  have H := (integral_pos_iff_support_of_nonneg (μ := ν) (fun u => sub_nonneg.mpr (hF u))
    ((packet_weight_integrable ν hM hm r).sub (packet_weight_integrable ν hM hm s))).2
      (lt_of_lt_of_le (pos_iff_ne_zero.mpr hn) (measure_mono hsup))
  rw [integral_sub (packet_weight_integrable ν hM hm r) (packet_weight_integrable ν hM hm s)] at H
  exact sub_pos.mp H

/-- For a nondegenerate depth law and a packet containing a nonzero spectral
mode, the common residue in the fourth cumulant and cluster limit is strictly
positive. A bounded massive covariance supplies the square-integrability. -/
theorem flat_packet_cluster_residue_pos (w ν : Measure ℝ≥0) [IsProbabilityMeasure w] [IsFiniteMeasure ν]
    (hw : ¬ ∃ r : ℝ≥0, ∀ᵐ s ∂w, s = r) (hn : ν (Ioi 0) ≠ 0)
    {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) :
    0 < variance (flatPacketVariance ν M m) w := by
  let v := flatPacketVariance ν M m
  have hd : StrictAnti v := flat_packet_strict_decrease ν hn hM hm
  have hi : MemLp v 2 w := by
    apply MemLp.of_bound hd.antitone.measurable.aestronglyMeasurable (v 0)
    exact Eventually.of_forall fun r => by
      have hnon : 0 ≤ v r := integral_nonneg fun u => (packet_weight_bounds hM hm r u).1
      rw [Real.norm_of_nonneg hnon]
      exact hd.antitone (zero_le r)
  apply lt_of_le_of_ne (variance_nonneg v w)
  intro he
  have hz : evariance v w = 0 := by rw [← ofReal_variance hi, ← he]; simp
  have hc := (evariance_eq_zero_iff hi.aemeasurable).mp hz
  obtain ⟨r,hr⟩ := hc.exists
  apply hw
  refine ⟨r, hc.mono fun s h => hd.injective (h.trans hr.symm)⟩

end UV.SharedDepthSource
