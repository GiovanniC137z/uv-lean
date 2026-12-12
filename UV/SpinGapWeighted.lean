import UV.SpinGapRows

/-! Weighted complex Hilbert–Schmidt operators from real pointwise bounds.
The complex extension and column argument follow the construction of
the charged scalar heat, replacing its explicit rows by the order bound. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open UV.ContinueCollarHSIdentity (collarHSSq)
open scoped ENNReal InnerProductSpace

def complexifyReal (T : RealRadialL2 →L[ℝ] RealRadialL2) : ComplexRadialL2 →L[ℝ] ComplexRadialL2 :=
  (complexEmbed.comp T).comp realPart +
    Complex.I • (complexEmbed.comp T).comp imagPart

theorem complexifyReal_apply (T : RealRadialL2 →L[ℝ] RealRadialL2) (f : ComplexRadialL2) :
    complexifyReal T f = complexEmbed (T (realPart f)) +
      Complex.I • complexEmbed (T (imagPart f)) := rfl

theorem complexifyReal_I (T : RealRadialL2 →L[ℝ] RealRadialL2) (f : ComplexRadialL2) :
    complexifyReal T (Complex.I • f) = Complex.I • complexifyReal T f := by
  rw [complexifyReal_apply, realPart_I_smul, imagPart_I_smul, map_neg, map_neg,
    complexifyReal_apply, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  exact add_comm _ _

/-- The extension is genuinely complex-linear and continuous. -/
def complexify (T : RealRadialL2 →L[ℝ] RealRadialL2) : ComplexRadialL2 →L[ℂ] ComplexRadialL2 where
  toFun := complexifyReal T
  map_add' := (complexifyReal T).map_add
  map_smul' z f := by
    rw [← Complex.re_add_im z]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul,
      complexifyReal_I, RingHom.id_apply]
  cont := (complexifyReal T).continuous

theorem complexify_apply (T : RealRadialL2 →L[ℝ] RealRadialL2) (f : ComplexRadialL2) :
    complexify T f = complexEmbed (T (realPart f)) +
      Complex.I • complexEmbed (T (imagPart f)) := rfl

private theorem complex_radial_norm_sq_integral (v : ComplexRadialL2) :
    ‖v‖^2 = ∫ r, ‖v r‖^2 ∂radialMeasure := by
  have hi := L2.integrable_inner (𝕜 := ℂ) v v
  have he := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) v v)
  rw [← integral_re hi] at he
  simpa only [← norm_sq_eq_re_inner] using he


theorem weighted_columns {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ RealRadialL2)
    (T : RealRadialL2 →L[ℝ] RealRadialL2) (D : ℝ → ℝ)
    (hn : ∀ r, 0 ≤ D r) (hb : ∀ f : RealRadialL2, ∀ᵐ r ∂radialMeasure, (T f r)^2 ≤ D r*‖f‖^2)
    (F : ℝ → ℂ) (hF : AEStronglyMeasurable F radialMeasure) {K : ℝ}
    (hK : ∀ᵐ r ∂radialMeasure, ‖F r‖^2 * D r ≤ K) :
    ∃ A : ComplexRadialL2 →L[ℂ] ComplexRadialL2,
      (∀ x, ∀ᵐ r ∂radialMeasure, A x r = F r * complexify T x r) ∧
      Summable (fun i => ‖A (complexRadialBasis b i)‖^2) ∧
      collarHSSq (complexRadialBasis b) A ≤ ENNReal.ofReal K := by
  classical
  let B := complexRadialBasis b
  let S := complexify T
  let φ (i : ι) (r : ℝ) := F r * S (B i) r
  have hφm (i : ι) : AEStronglyMeasurable (φ i) radialMeasure :=
    hF.mul (Lp.aestronglyMeasurable (S (B i)))
  have hterm (i : ι) : ∀ᵐ r ∂radialMeasure, ‖φ i r‖^2 = ‖F r‖^2 * (T (b i) r)^2 := by
    have he : S (B i) = complexEmbed (T (b i)) := by
      simp [S,B,complexify_apply,complexRadialBasis_apply]
    filter_upwards [complexEmbed_coe (T (b i))] with r hr
    dsimp only [φ]
    rw [he,hr,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hI : Integrable (fun _r => K) radialMeasure :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hφbound (i : ι) : ∀ᵐ r ∂radialMeasure, ‖φ i r‖^2 ≤ K := by
    filter_upwards [hterm i,hb (b i),hK] with r hr hi hk
    rw [b.orthonormal.norm_eq_one,one_pow,mul_one] at hi
    rw [hr]
    exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans hk
  have hφi (i : ι) : Integrable (fun r => ‖φ i r‖^2) radialMeasure := by
    apply hI.mono' ((hφm i).norm.pow 2)
    filter_upwards [hφbound i] with r hr
    change ‖(‖φ i r‖^2 : ℝ)‖ ≤ K
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hr
  have hφLp (i : ι) : MemLp (φ i) 2 radialMeasure :=
    (memLp_two_iff_integrable_sq_norm (hφm i)).mpr (hφi i)
  let col (i : ι) : ComplexRadialL2 := (hφLp i).toLp (φ i)
  have hcol (i : ι) : ∀ᵐ r ∂radialMeasure, col i r = φ i r := (hφLp i).coeFn_toLp
  have hnorm (i : ι) : ‖col i‖^2 = ∫ r, ‖φ i r‖^2 ∂radialMeasure := by
    rw [complex_radial_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hcol i] with r hr
    rw [hr]
  have hfinite (s : Finset ι) : ∑ i ∈ s, ‖col i‖^2 ≤ ∫ _r, K ∂radialMeasure := by
    rw [Finset.sum_congr rfl (fun i _ => hnorm i),
      ← integral_finset_sum _ (fun i _ => hφi i)]
    apply integral_mono_ae (integrable_finset_sum s (fun i _ => hφi i)) hI
    have hEvery : ∀ᵐ r ∂radialMeasure, ∀ i ∈ s,
        ‖φ i r‖^2 = ‖F r‖^2 * (T (b i) r)^2 :=
      (Filter.eventually_all_finset s).mpr (fun i _ => hterm i)
    filter_upwards [hEvery,finite_column_bound b T D hn hb s,hK] with r hr hf hk
    rw [Finset.sum_congr rfl hr,←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans hk
  have hsum : Summable (fun i => ‖col i‖^2) :=
    summable_of_sum_le (fun i => sq_nonneg ‖col i‖) hfinite
  have hsumle : (∑' i, ‖col i‖^2) ≤ ∫ _r, K ∂radialMeasure :=
    hsum.tsum_le_of_sum_le hfinite
  obtain ⟨A, hA, hAb, _⟩ := weighted_operator_from_columns B S F col hcol hsum
  have hsA : Summable (fun i => ‖A (B i)‖^2) := by simpa only [hAb] using hsum
  simp [radialMeasure,integral_const] at hsumle
  refine ⟨A, hA, hsA, ?_⟩
  unfold collarHSSq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖A (B i)‖) hsA]
  apply ENNReal.ofReal_le_ofReal
  simpa only [hAb] using hsumle


end UV.SpinGap
