import UV.ExpandedRadialOperatorHeatSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import UV.ContinueCollarEigenWeight
import UV.ContinueCollarWeightedOperator
import UV.FurtherBoundaryCollar
import UV.ExpandedRadialOperatorHeatRows
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import UV.ExpandedRadialOperatorHeatSemigroup
import Mathlib.Analysis.Calculus.Deriv.Slope
import UV.FurtherBoundaryEnvelope

/-!
Actual charged heat representation, weighted collar construction, and joint
proper-time estimates. Related previously uncompiled proof blocks share one
import load. Each block has a closed section; public declaration names remain
unchanged. The determinant-envelope block is conditional on the stated
literal determinant log bound, and does not assert that source bound.
-/

/-! ## ExpandedRadialOperatorWeightedHeat -/

/-!
The actual weighted radial heat operator is obtained by extending its
literal square-summable columns. The resulting operator agrees almost
everywhere with multiplication after the constructed heat semigroup on
every input vector. The integrability hypothesis below is a scalar
condition on the already identified diagonal; estimates for specific
weights are a separate step.
-/

noncomputable section WeightedHeat

open Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure collarHSSq)
open scoped ENNReal InnerProductSpace

namespace UV.ExpandedRadialOperator

private theorem complex_radial_norm_sq_integral (v : ComplexRadialL2) :
    ‖v‖^2 = ∫ r, ‖v r‖^2 ∂radialMeasure := by
  have hi := L2.integrable_inner (𝕜 := ℂ) v v
  have he := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) v v)
  rw [← integral_re hi] at he
  simpa only [← norm_sq_eq_re_inner] using he

/-- An actual bounded Hilbert–Schmidt realization of multiplication
after radial heat evolution. No kernel-row or operator-column
identification is assumed: both are supplied by the actual construction. -/
theorem exists_weighted_complexRadialHeat {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t)
    (F : ℝ → ℂ) (hF : AEStronglyMeasurable F radialMeasure)
    (hI : Integrable (fun r => ‖F r‖^2 * spectralHeatDiagonal c b e (2*t) r) radialMeasure) :
    ∃ A : ComplexRadialL2 →L[ℂ] ComplexRadialL2,
      (∀ x, ∀ᵐ r ∂radialMeasure, A x r = F r * complexRadialHeat hc b e he t x r) ∧
      Summable (fun i => ‖A (complexRadialBasis b i)‖^2) ∧
      ‖A‖^2 ≤ ∫ r, ‖F r‖^2 * spectralHeatDiagonal c b e (2*t) r ∂radialMeasure ∧
      collarHSSq (complexRadialBasis b) A ≤ ENNReal.ofReal
        (∫ r, ‖F r‖^2 * spectralHeatDiagonal c b e (2*t) r ∂radialMeasure) := by
  classical
  let B := complexRadialBasis b
  let S := complexRadialHeat hc b e he t
  let φ (i : ι) (r : ℝ) := F r * S (B i) r
  let D (r : ℝ) := ‖F r‖^2 * spectralHeatDiagonal c b e (2*t) r
  have hφm (i : ι) : AEStronglyMeasurable (φ i) radialMeasure :=
    hF.mul (Lp.aestronglyMeasurable (S (B i)))
  have hφbound (i : ι) : ∀ᵐ r ∂radialMeasure, ‖φ i r‖^2 ≤ D r := by
    filter_upwards [complexRadialHeat_column_coe hc b e he ht i] with r hr
    change ‖F r * complexRadialHeat hc b e he t (complexRadialBasis b i) r‖^2 ≤ _
    rw [norm_mul, mul_pow, hr, complexHeatRow_inner, heatRowCoefficient_norm_sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ‖F r‖)
    exact (actual_heat_diagonal_summable hc b e he (mul_pos (by norm_num) ht) r).le_tsum i
      (fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
  have hφi (i : ι) : Integrable (fun r => ‖φ i r‖^2) radialMeasure := by
    apply hI.mono' ((hφm i).norm.pow 2)
    filter_upwards [hφbound i] with r hr
    change ‖(‖φ i r‖^2 : ℝ)‖ ≤ D r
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
  have hfinite (s : Finset ι) : ∑ i ∈ s, ‖col i‖^2 ≤ ∫ r, D r ∂radialMeasure := by
    rw [Finset.sum_congr rfl (fun i _ => hnorm i),
      ← integral_finset_sum _ (fun i _ => hφi i)]
    apply integral_mono_ae (integrable_finset_sum s (fun i _ => hφi i)) hI
    have hEvery : ∀ᵐ r ∂radialMeasure, ∀ i ∈ s,
        S (B i) r = ⟪complexHeatRow hc b e he ht r, B i⟫_ℂ :=
      (Filter.eventually_all_finset s).mpr (fun i _ => complexRadialHeat_column_coe hc b e he ht i)
    filter_upwards [hEvery] with r hr
    have hterm (i : ι) (hi : i ∈ s) : ‖φ i r‖^2 =
        ‖F r‖^2 * (Real.exp (-((2*t)*(e i)⁻¹)) * (greenEigenmode c (e i) (b i) r)^2) := by
      dsimp only [φ]
      rw [norm_mul, mul_pow, hr i hi, complexHeatRow_inner, heatRowCoefficient_norm_sq]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ‖F r‖)
    exact (actual_heat_diagonal_summable hc b e he (mul_pos (by norm_num) ht) r).sum_le_tsum s
      (fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
  have hsum : Summable (fun i => ‖col i‖^2) :=
    summable_of_sum_le (fun i => sq_nonneg ‖col i‖) hfinite
  have hsumle : (∑' i, ‖col i‖^2) ≤ ∫ r, D r ∂radialMeasure :=
    hsum.tsum_le_of_sum_le hfinite
  obtain ⟨A, hA, hAb, hAn⟩ := weighted_operator_from_columns B S F col hcol hsum
  have hsA : Summable (fun i => ‖A (B i)‖^2) := by simpa only [hAb] using hsum
  refine ⟨A, hA, hsA, hAn.trans hsumle, ?_⟩
  unfold collarHSSq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖A (B i)‖) hsA]
  apply ENNReal.ofReal_le_ofReal
  simpa only [hAb] using hsumle

end UV.ExpandedRadialOperator

end WeightedHeat


/-! ## ExpandedRadialOperatorHeatBounds -/

/-! Global convergence, continuity and bounds for the actual diagonal
heat series. These properties follow from a single summable majorant
uniform in the spatial variable. -/

noncomputable section HeatBounds

open Set MeasureTheory
open UV.CollarEigenmode
open scoped InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem actual_green_index_countable {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) : Countable ι := by
  have hs := (actual_green_eigenvalues_square_summable hc b e he).countable_support
  have hsupport : Function.support (fun i => (e i)^2) = Set.univ := by
    ext i
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact pow_ne_zero 2 (greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)).ne'
  rw [hsupport] at hs
  exact Set.countable_univ_iff.mp hs

theorem spectralHeatDiagonal_nonneg {ι : Type*} (c : ℝ)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ) (t r : ℝ) :
    0 ≤ spectralHeatDiagonal c b e t r :=
  tsum_nonneg (fun _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))

theorem actual_heat_mode_uniform_bound {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ (i : ι) (r : ℝ),
      Real.exp (-(t*(e i)⁻¹)) * (greenEigenmode c (e i) (b i) r)^2 ≤
        (C/t^4) * (e i)^2 := by
  obtain ⟨B, _hB, hbound⟩ := greenEigenmode_uniform_bound hc
  refine ⟨B^2 * 24, by positivity, ?_⟩
  intro t ht i r
  have hp := greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  have hm := pow_le_pow_left₀ (abs_nonneg _) (hbound (e i) (b i) hp
    (b.orthonormal.norm_eq_one i) r) 2
  rw [sq_abs, mul_pow] at hm
  have hP := heat_polynomial_bound ht (inv_pos.mpr hp)
  rw [inv_inv] at hP
  calc
    _ ≤ Real.exp (-(t*(e i)⁻¹)) * (B^2 * ((e i)⁻¹)^2) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
    _ = B^2 * (((e i)⁻¹)^2 * Real.exp (-(t*(e i)⁻¹))) := by ring
    _ ≤ B^2 * ((24/t^4) * (e i)^2) := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
    _ = _ := by ring

theorem actual_heat_diagonal_continuous {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t) :
    Continuous (spectralHeatDiagonal c b e t) := by
  obtain ⟨C, _hC, hbound⟩ := actual_heat_mode_uniform_bound hc b e he
  apply continuous_tsum
    (fun i => continuous_const.mul ((greenEigenmode_continuous hc (e i) (b i)).pow 2))
    ((actual_green_eigenvalues_square_summable hc b e he).mul_left (C/t^4))
  intro i r
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
  exact hbound t ht i r

theorem actual_heat_diagonal_global_bound {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ r : ℝ,
      spectralHeatDiagonal c b e t r ≤ C/t^4 := by
  obtain ⟨C, hC, hbound⟩ := actual_heat_mode_uniform_bound hc b e he
  have hs := actual_green_eigenvalues_square_summable hc b e he
  refine ⟨C * ∑' i, (e i)^2, mul_nonneg hC (tsum_nonneg (fun i => sq_nonneg _)), ?_⟩
  intro t ht r
  have h := Summable.tsum_le_tsum (fun i => hbound t ht i r)
    (actual_heat_diagonal_summable hc b e he ht r) (hs.mul_left (C/t^4))
  rw [tsum_mul_left] at h
  convert h using 1
  ring

theorem actual_heat_diagonal_dirichlet {ι : Type*} (c : ℝ)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ) (t : ℝ) :
    spectralHeatDiagonal c b e t 0 = 0 ∧ spectralHeatDiagonal c b e t 1 = 0 := by
  constructor
  · have h0 (i : ι) : greenEigenmode c (e i) (b i) 0 = 0 :=
      (greenEigenmode_dirichlet c (e i) (b i)).1
    simp only [spectralHeatDiagonal, h0,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, tsum_zero]
  · have h1 (i : ι) : greenEigenmode c (e i) (b i) 1 = 0 :=
      (greenEigenmode_dirichlet c (e i) (b i)).2
    simp only [spectralHeatDiagonal, h1,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, tsum_zero]

end UV.ExpandedRadialOperator

end HeatBounds


/-! ## ExpandedRadialOperatorHeatGrowth -/

/-! The actual radial heat diagonal absorbs the logarithmic determinant
growth class at every fixed positive time. This discharges the scalar
integrability condition needed by the weighted-operator construction. -/

noncomputable section HeatGrowth

open Real Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace

namespace UV.ExpandedRadialOperator

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

private theorem logWeight_two_scale_bound {A b d t : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hd : 0 < d) (ht : 0 < t) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/2 ∧ ∀ r : ℝ, 0 < r → r ≤ h →
      Real.exp (logWeight A r) *
        (Real.exp (-b/r^3) + Real.exp (-(t*(d/r^8)))) ≤ 2 := by
  obtain ⟨β, hβ, hβ1, hlog⟩ := logWeight_tame hA hb
  let h := min β (min (1/2) (t*d/b))
  have hh : 0 < h := lt_min hβ (lt_min (by norm_num) (div_pos (mul_pos ht hd) hb))
  have hhβ : h ≤ β := min_le_left _ _
  have hhhalf : h ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hhscale : h ≤ t*d/b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h, hh, hhhalf, ?_⟩
  intro r hr hrh
  have hr1 : r ≤ 1 := (hrh.trans hhβ).trans hβ1
  have hL : logWeight A r ≤ b/r^3 := hlog r hr (hrh.trans hhβ)
  have h4 : r^4 ≤ 1 := pow_le_one₀ hr.le hr1
  have h5 : r^5 ≤ t*d/b := by
    calc
      _ = r*r^4 := by ring
      _ ≤ r*1 := mul_le_mul_of_nonneg_left h4 hr.le
      _ = r := by ring
      _ ≤ _ := hrh.trans hhscale
  have h5b : b*r^5 ≤ t*d := by
    simpa only [mul_comm] using (le_div_iff₀ hb).mp h5
  have hscale : b/r^3 ≤ t*(d/r^8) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hr 8)).mpr
    have hid : (b/r^3)*r^8 = b*r^5 := by field_simp [hr.ne']
    rw [hid]
    exact h5b
  have hfirst : Real.exp (logWeight A r) * Real.exp (-b/r^3) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    rw [neg_div]
    linarith
  have hsecond : Real.exp (logWeight A r) * Real.exp (-(t*(d/r^8))) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    linarith
  rw [mul_add]
  linarith

theorem log_growth_weighted_heat_integrable {ι : Type*} {c A t : ℝ}
    (hc : 0 < c) (hA : 0 < A) (ht : 0 < t)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℂ) (hF : AEStronglyMeasurable F radialMeasure)
    (hFb : ∀ r ∈ Ioc (0 : ℝ) 1, ‖F r‖^2 ≤ Real.exp (logWeight A r)) :
    Integrable (fun r => ‖F r‖^2 * spectralHeatDiagonal c b e (2*t) r) radialMeasure := by
  obtain ⟨C, hC, htip⟩ := actual_heat_diagonal_two_scale_bound hc b e he
  obtain ⟨G, hG, hglobal⟩ := actual_heat_diagonal_global_bound hc b e he
  obtain ⟨h, hh, hhhalf, hsmall⟩ := logWeight_two_scale_bound hA
    (show 0 < 7*c/8 by positivity) (show 0 < 27*c^2/1024 by positivity) ht
  let M := 2*(C/t^4) + Real.exp (logWeight A h) * (G/(2*t)^4)
  have hmeas : AEStronglyMeasurable
      (fun r => ‖F r‖^2 * spectralHeatDiagonal c b e (2*t) r) radialMeasure :=
    (hF.norm.pow 2).mul
      (actual_heat_diagonal_continuous hc b e he (show 0 < 2*t by positivity)).aestronglyMeasurable
  apply (integrable_const M).mono' hmeas
  filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
  change ‖‖F r‖^2 * spectralHeatDiagonal c b e (2*t) r‖ ≤ M
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (spectralHeatDiagonal_nonneg c b e (2*t) r))]
  by_cases hrh : r ≤ h
  · have hrhalf : 2*r ≤ 1 := by linarith
    calc
      _ ≤ Real.exp (logWeight A r) * ((C/t^4) *
          (Real.exp (-(7*c/8)/r^3) + Real.exp (-(t*((27*c^2/1024)/r^8))))) :=
        mul_le_mul (hFb r hr) (htip t r ht hr.1 hrhalf)
          (spectralHeatDiagonal_nonneg c b e (2*t) r) (Real.exp_nonneg _)
      _ = (C/t^4) * (Real.exp (logWeight A r) *
          (Real.exp (-(7*c/8)/r^3) + Real.exp (-(t*((27*c^2/1024)/r^8))))) := by ring
      _ ≤ (C/t^4)*2 := mul_le_mul_of_nonneg_left (hsmall r hr.1 hrh) (by positivity)
      _ ≤ M := by
        dsimp [M]
        nlinarith [mul_nonneg (Real.exp_nonneg (logWeight A h))
          (div_nonneg hG (pow_nonneg (show 0 ≤ 2*t by positivity) 4))]
  · have hFouter : ‖F r‖^2 ≤ Real.exp (logWeight A h) :=
      (hFb r hr).trans (Real.exp_le_exp.mpr (logWeight_anti hA.le hh (le_of_not_ge hrh) hr.2))
    calc
      _ ≤ Real.exp (logWeight A h) * (G/(2*t)^4) :=
        mul_le_mul hFouter (hglobal (2*t) (mul_pos (by norm_num) ht) r)
          (spectralHeatDiagonal_nonneg c b e (2*t) r) (Real.exp_nonneg _)
      _ ≤ M := le_add_of_nonneg_left (by positivity)

end UV.ExpandedRadialOperator

end HeatGrowth


/-! ## ExpandedRadialOperatorWeightedGrowth -/

/-! Actual Hilbert–Schmidt realization of determinant-weighted radial
heat evolution. The logarithmic growth assumption is a pointwise
condition on the multiplier; all operator, spectral and integrability
ingredients are derived from the singular radial Green operator. -/

noncomputable section WeightedGrowth

open Set MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure collarHSSq)
open scoped ENNReal InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem exists_log_growth_weighted_complexRadialHeat {ι : Type*} {c A t : ℝ}
    (hc : 0 < c) (hA : 0 < A) (ht : 0 < t)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℂ) (hF : AEStronglyMeasurable F radialMeasure)
    (hFb : ∀ r ∈ Ioc (0 : ℝ) 1, ‖F r‖^2 ≤ Real.exp (logWeight A r)) :
    ∃ T : ComplexRadialL2 →L[ℂ] ComplexRadialL2,
      (∀ x, ∀ᵐ r ∂radialMeasure, T x r = F r * complexRadialHeat hc b e he t x r) ∧
      Summable (fun i => ‖T (complexRadialBasis b i)‖^2) ∧
      ‖T‖^2 ≤ ∫ r, ‖F r‖^2 * spectralHeatDiagonal c b e (2*t) r ∂radialMeasure ∧
      collarHSSq (complexRadialBasis b) T ≤ ENNReal.ofReal
        (∫ r, ‖F r‖^2 * spectralHeatDiagonal c b e (2*t) r ∂radialMeasure) :=
  exists_weighted_complexRadialHeat hc b e he ht F hF
    (log_growth_weighted_heat_integrable hc hA ht b e he F hF hFb)

/-- A growth bound on the multiplier itself also suffices; squaring
only doubles its logarithmic-growth constant. -/
theorem log_growth_norm_implies_sq_growth {A : ℝ} (F : ℝ → ℂ)
    (hF : ∀ r ∈ Ioc (0 : ℝ) 1, ‖F r‖ ≤ Real.exp (logWeight A r)) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ‖F r‖^2 ≤ Real.exp (logWeight (2*A) r) := by
  intro r hr
  have h := pow_le_pow_left₀ (norm_nonneg _) (hF r hr) 2
  have he : (Real.exp (logWeight A r))^2 = Real.exp (logWeight (2*A) r) := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold logWeight
    norm_num
    ring
  exact h.trans_eq he

end UV.ExpandedRadialOperator

end WeightedGrowth


/-! ## ExpandedRadialOperatorCollar -/

/-! The actual retained-readout collar has a bounded Hilbert–Schmidt
realization and the exact positive diagonal trace identity. The scalar
multiplier, the heat operator and its diagonal all use the same radial
coordinate. -/

noncomputable section Collar

open Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity
open scoped ENNReal InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem weighted_heat_injective {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (t : ℝ)
    (F : ℝ → ℂ) (hF : ∀ᵐ r ∂radialMeasure, F r ≠ 0)
    (T : ComplexRadialL2 →L[ℂ] ComplexRadialL2)
    (hT : ∀ x, ∀ᵐ r ∂radialMeasure, T x r = F r * complexRadialHeat hc b e he t x r) :
    Function.Injective T := by
  apply (injective_iff_map_eq_zero T).mpr
  intro x hx
  apply complexRadialHeat_injective hc b e he t
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hT x, hF, Lp.coeFn_zero ℂ 2 radialMeasure] with r hr hn hz
  rw [hx, hz] at hr
  exact (eq_zero_of_ne_zero_of_mul_left_eq_zero hn hr.symm).trans hz.symm

theorem exists_actual_retained_collar {ι : Type*} {c A t : ℝ}
    (hc : 0 < c) (hA : 0 < A) (ht : 0 < t)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℝ) (hF : AEStronglyMeasurable F radialMeasure)
    (hF0 : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ F r)
    (hFb : ∀ r ∈ Ioc (0 : ℝ) 1, F r ≤ Real.exp (logWeight A r)) :
    ∃ T : ComplexRadialL2 →L[ℂ] ComplexRadialL2,
      (∀ x, ∀ᵐ r ∂radialMeasure,
        T x r = weightedCollarMultiplier F t r * complexRadialHeat hc b e he t x r) ∧
      Summable (fun i => ‖T (complexRadialBasis b i)‖^2) ∧
      collarHSSq (complexRadialBasis b) T =
        ∫⁻ r, ENNReal.ofReal (F r * Real.exp (-r^2/t) *
          spectralHeatDiagonal c b e (2*t) r) ∂radialMeasure := by
  have hM : AEStronglyMeasurable (weightedCollarMultiplier F t) radialMeasure := by
    unfold weightedCollarMultiplier
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hF).mul
        (by fun_prop : Continuous (fun r : ℝ => Real.exp (-r^2/(2*t)))).aestronglyMeasurable)
  have hMb : ∀ r ∈ Ioc (0 : ℝ) 1,
      ‖weightedCollarMultiplier F t r‖^2 ≤ Real.exp (logWeight A r) := by
    intro r hr
    rw [weighted_collar_multiplier_norm_sq (hF0 r hr)]
    exact (mul_le_of_le_one_right (hF0 r hr)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) ht.le))).trans
      (hFb r hr)
  obtain ⟨T, hT, hs, _hn, _hhs⟩ := exists_log_growth_weighted_complexRadialHeat
    hc hA ht b e he (weightedCollarMultiplier F t) hM hMb
  letI : Countable ι := actual_green_index_countable hc b e he
  refine ⟨T, hT, hs, ?_⟩
  apply weighted_collar_hs_sq_diagonal (complexRadialBasis b)
    (rows := complexHeatRow hc b e he ht)
  · filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    exact hF0 r hr
  · exact Eventually.of_forall (complexHeatRow_norm_sq hc b e he ht)
  · intro i
    filter_upwards [hT (complexRadialBasis b i),
      complexRadialHeat_column_coe hc b e he ht i] with r htr hsr
    rw [htr, hsr]

end UV.ExpandedRadialOperator

end Collar


/-! ## ExpandedRadialOperatorJointScalar -/

/-! Scalar absorption of logarithmic determinant growth in the two
actual spectral heat scales, retaining the same radial Gaussian
readout. The resulting stretched exponential is uniform in radius. -/

noncomputable section JointScalar

open Real Set MeasureTheory
open UV.CollarEigenmode

namespace UV.ExpandedRadialOperator

theorem logWeight_subcubic_envelope {A k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      Real.exp (logWeight A r) ≤ M * Real.exp (k/r^3) := by
  obtain ⟨h, hh, _hh1, hsmall⟩ := logWeight_tame hA hk
  let M := Real.exp |logWeight A h|
  have hM : 0 < M := Real.exp_pos _
  have hM1 : 1 ≤ M := Real.one_le_exp_iff.mpr (abs_nonneg _)
  refine ⟨M, hM, ?_⟩
  intro r hr
  by_cases hrh : r ≤ h
  · exact (Real.exp_le_exp.mpr (hsmall r hr.1 hrh)).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) hM1)
  · have hlog := (logWeight_anti hA.le hh (le_of_not_ge hrh) hr.2).trans (le_abs_self _)
    exact (Real.exp_le_exp.mpr hlog).trans
      (le_mul_of_one_le_right hM.le (Real.one_le_exp_iff.mpr
        (div_nonneg hk.le (pow_nonneg hr.1.le 3))))

private theorem fifth_scale_identity {r : ℝ} (hr : 0 ≤ r) :
    (r^5) ^ (-3/5 : ℝ) = (r^3)⁻¹ := by
  rw [← Real.rpow_natCast r 5, ← Real.rpow_mul hr]
  change r ^ ((5 : ℝ)*(-3/5)) = _
  rw [show (5 : ℝ)*(-3/5) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hr, Real.rpow_natCast]

private theorem scale_rate_small {r t : ℝ} (hr : 0 < r) (h : r^5 ≤ t) :
    t ^ (-3/5 : ℝ) ≤ (r^3)⁻¹ := by
  rw [← fifth_scale_identity hr.le]
  exact Real.rpow_le_rpow_of_exponent_nonpos (pow_pos hr 5) h (by norm_num)

private theorem scale_rate_large {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : t ≤ r^5) :
    t ^ (-3/5 : ℝ) ≤ r^2/t := by
  apply (le_div_iff₀ ht).mpr
  rw [← Real.rpow_add_one ht.ne']
  convert Real.rpow_le_rpow ht.le h (show (0 : ℝ) ≤ 2/5 by norm_num) using 1
  · norm_num
  · rw [← Real.rpow_natCast r 5, ← Real.rpow_mul hr.le]
    norm_num

private theorem mixed_phase_absorbs_inverse_cube {r t k d : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hkd : k^2 ≤ d) :
    2*k/r^3 ≤ r^2/t + t*(d/r^8) := by
  have hpoly : 2*k*t*r^5 ≤ r^10 + d*t^2 := by
    have h := sq_nonneg (r^5-k*t)
    have hdk := mul_le_mul_of_nonneg_right hkd (sq_nonneg t)
    nlinarith only [h, hdk]
  calc
    _ = (2*k*t*r^5)/(t*r^8) := by field_simp [hr.ne', ht.ne']
    _ ≤ (r^10+d*t^2)/(t*r^8) := div_le_div_of_nonneg_right hpoly (by positivity)
    _ = _ := by field_simp [hr.ne', ht.ne']

theorem retained_two_scale_scalar_bound {b d k t r : ℝ}
    (_hb : 0 < b) (hd : 0 < d) (hk : 0 < k)
    (hkb : k ≤ b/2) (hkhalf : k ≤ 1/2) (hkd : k ≤ d/2)
    (ht : 0 < t) (hr : 0 < r) :
    Real.exp (k/r^3) * Real.exp (-r^2/t) *
      (Real.exp (-b/r^3) + Real.exp (-(t*(d/r^8)))) ≤
        2 * Real.exp (-k * t ^ (-3/5 : ℝ)) := by
  have hkinv : k^2 ≤ d := by
    have hk1 : k ≤ 1 := by linarith
    have hk2 : k^2 ≤ k := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hk1 hk.le
    exact hk2.trans (by linarith)
  have hAM := mixed_phase_absorbs_inverse_cube hr ht hkinv
  have hlow : k/r^3 + -r^2/t + -b/r^3 ≤ -k * t ^ (-3/5 : ℝ) := by
    by_cases hrt : r^5 ≤ t
    · have hS := mul_le_mul_of_nonneg_left (scale_rate_small hr hrt) hk.le
      have hB := div_le_div_of_nonneg_right (show 2*k ≤ b by linarith) (pow_pos hr 3).le
      have hp : 0 ≤ r^2/t := div_nonneg (sq_nonneg r) ht.le
      simp only [div_eq_mul_inv] at hS hB hp ⊢
      nlinarith
    · have hS := mul_le_mul_of_nonneg_left (scale_rate_large hr ht (le_of_not_ge hrt)) hk.le
      have hK : k*(r^2/t) ≤ r^2/t :=
        mul_le_of_le_one_left (div_nonneg (sq_nonneg r) ht.le) (by linarith)
      have hB := div_le_div_of_nonneg_right (show k ≤ b by linarith) (pow_pos hr 3).le
      simp only [div_eq_mul_inv] at hS hK hB ⊢
      nlinarith
  have hhigh : k/r^3 + -r^2/t + -(t*(d/r^8)) ≤ -k * t ^ (-3/5 : ℝ) := by
    have hrate : 2*k*t ^ (-3/5 : ℝ) ≤ r^2/t + t*(d/r^8) := by
      by_cases hrt : r^5 ≤ t
      · have hS := mul_le_mul_of_nonneg_left (scale_rate_small hr hrt) (show 0 ≤ 2*k by positivity)
        have hD : 2*k/r^3 ≤ d/r^3 :=
          div_le_div_of_nonneg_right (by linarith) (pow_pos hr 3).le
        have hE : d/r^3 ≤ t*(d/r^8) := by
          calc
            _ = r^5*(d/r^8) := by field_simp [hr.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_right hrt (by positivity)
        have hp : 0 ≤ r^2/t := by positivity
        simp only [div_eq_mul_inv] at hS hD hE hp ⊢
        nlinarith
      · have hS := mul_le_mul_of_nonneg_left (scale_rate_large hr ht (le_of_not_ge hrt))
          (show 0 ≤ 2*k by positivity)
        have hK : (2*k)*(r^2/t) ≤ r^2/t :=
          mul_le_of_le_one_left (by positivity) (by linarith)
        have hp : 0 ≤ t*(d/r^8) := by positivity
        nlinarith
    simp only [div_eq_mul_inv] at hAM hrate ⊢
    nlinarith
  rw [mul_add]
  have h1 : Real.exp (k/r^3) * Real.exp (-r^2/t) * Real.exp (-b/r^3) ≤
      Real.exp (-k*t ^ (-3/5 : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hlow
  have h2 : Real.exp (k/r^3) * Real.exp (-r^2/t) * Real.exp (-(t*(d/r^8))) ≤
      Real.exp (-k*t ^ (-3/5 : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hhigh
  linarith

end UV.ExpandedRadialOperator

end JointScalar


/-! ## ExpandedRadialOperatorJointHeat -/

/-! A uniform stretched-exponential bound for the actual charged heat
diagonal with a determinant weight and the retained Gaussian readout.
The polynomial t⁻⁴ factor is sufficient for joint proper-time
integrability and is derived without a heat-comparison assumption. -/

noncomputable section JointHeat

open Real Set MeasureTheory
open UV.CollarEigenmode

namespace UV.ExpandedRadialOperator

theorem actual_heat_diagonal_global_two_scale_bound {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ r ∈ Ioc (0 : ℝ) 1,
      spectralHeatDiagonal c b e (2*t) r ≤ (C/t^4) *
        (Real.exp (-(7*c/8)/r^3) + Real.exp (-(t*((27*c^2/1024)/r^8)))) := by
  obtain ⟨C, hC, htip⟩ := actual_heat_diagonal_two_scale_bound hc b e he
  obtain ⟨G, hG, hglobal⟩ := actual_heat_diagonal_global_bound hc b e he
  let a := 7*c/8
  have ha : 0 < a := by dsimp [a]; positivity
  let Q := C + G * Real.exp (8*a)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hCQ : C ≤ Q := le_add_of_nonneg_right (by positivity)
  refine ⟨Q, hQ, ?_⟩
  intro t ht r hr
  have hsum : 0 ≤ Real.exp (-a/r^3) + Real.exp (-(t*((27*c^2/1024)/r^8))) := by positivity
  by_cases hsmall : 2*r ≤ 1
  · exact (htip t r ht hr.1 hsmall).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCQ (by positivity)) hsum)
  · have hrhalf : (1/2 : ℝ) ≤ r := by linarith
    have hpow : (1/8 : ℝ) ≤ r^3 := by
      convert pow_le_pow_left₀ (show (0 : ℝ) ≤ 1/2 by norm_num) hrhalf 3 using 1
      norm_num
    have harg : 0 ≤ 8*a + -a/r^3 := by
      have hdiv : a/r^3 ≤ 8*a := (div_le_iff₀ (pow_pos hr.1 3)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_left hpow ha.le])
      rw [neg_div]
      linarith
    have hfree : spectralHeatDiagonal c b e (2*t) r ≤ G/t^4 :=
      (hglobal (2*t) (by positivity) r).trans
        (div_le_div_of_nonneg_left hG (pow_pos ht 4)
          (pow_le_pow_left₀ ht.le (by linarith) 4))
    calc
      _ ≤ G/t^4 := hfree
      _ ≤ (G/t^4) * Real.exp (8*a + -a/r^3) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_exp_iff.mpr harg) (div_nonneg hG (pow_nonneg ht.le 4))
      _ = ((G*Real.exp (8*a))/t^4) * Real.exp (-a/r^3) := by
        rw [Real.exp_add]
        ring
      _ ≤ (Q/t^4) * Real.exp (-a/r^3) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (le_add_of_nonneg_left hC) (by positivity)) (Real.exp_nonneg _)
      _ ≤ (Q/t^4) * (Real.exp (-a/r^3) + Real.exp (-(t*((27*c^2/1024)/r^8)))) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_nonneg _)) (by positivity)

theorem actual_retained_diagonal_bound {ι : Type*} {c A : ℝ}
    (hc : 0 < c) (hA : 0 < A)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℝ) (_hF0 : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ F r)
    (hFb : ∀ r ∈ Ioc (0 : ℝ) 1, F r ≤ Real.exp (logWeight A r)) :
    ∃ M k : ℝ, 0 ≤ M ∧ 0 < k ∧ ∀ t : ℝ, 0 < t → ∀ r ∈ Ioc (0 : ℝ) 1,
      F r * Real.exp (-r^2/t) * spectralHeatDiagonal c b e (2*t) r ≤
        (M/t^4) * Real.exp (-k * t ^ (-3/5 : ℝ)) := by
  obtain ⟨C, hC, hdiag⟩ := actual_heat_diagonal_global_two_scale_bound hc b e he
  let a := 7*c/8
  let d := 27*c^2/1024
  let k := min (a/2) (min (1/2) (d/2))
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hk : 0 < k := lt_min (div_pos ha (by norm_num))
    (lt_min (by norm_num) (div_pos hd (by norm_num)))
  have hka : k ≤ a/2 := min_le_left _ _
  have hkhalf : k ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hkd : k ≤ d/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M, hM, hweight⟩ := logWeight_subcubic_envelope hA hk
  refine ⟨2*M*C, k, by positivity, hk, ?_⟩
  intro t ht r hr
  have hF : F r ≤ M*Real.exp (k/r^3) := (hFb r hr).trans (hweight r hr)
  calc
    _ ≤ (M*Real.exp (k/r^3)) * Real.exp (-r^2/t) *
        ((C/t^4) * (Real.exp (-a/r^3) + Real.exp (-(t*(d/r^8))))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hF (Real.exp_nonneg _))
        (hdiag t ht r hr) (spectralHeatDiagonal_nonneg c b e (2*t) r) (by positivity)
    _ = (M*C/t^4) * (Real.exp (k/r^3) * Real.exp (-r^2/t) *
        (Real.exp (-a/r^3) + Real.exp (-(t*(d/r^8))))) := by ring
    _ ≤ (M*C/t^4) * (2*Real.exp (-k*t ^ (-3/5 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (retained_two_scale_scalar_bound ha hd hk hka hkhalf hkd ht hr.1) (by positivity)
    _ = _ := by ring

end UV.ExpandedRadialOperator

end JointHeat


/-! ## ExpandedRadialOperatorJointCollar -/

/-! Joint proper-time integrability for the actual determinant-weighted
charged radial heat collars. The operator realization, diagonal trace
identity and two-scale estimate have all been constructed from the
literal radial operator in the preceding modules. -/

noncomputable section JointCollar

open Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity
open scoped ENNReal InnerProductSpace

namespace UV.ExpandedRadialOperator

private theorem radial_lintegral_le_constant {f : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ C) :
    (∫⁻ r, f r ∂radialMeasure) ≤ C := by
  calc
    _ ≤ ∫⁻ _r, C ∂radialMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact h r hr
    _ = _ := by
      rw [lintegral_const]
      norm_num [radialMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]

theorem actual_retained_diagonal_joint_finite {ι : Type*} {c A T : ℝ}
    (hc : 0 < c) (hA : 0 < A)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℝ) (hF0 : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ F r)
    (hFb : ∀ r ∈ Ioc (0 : ℝ) 1, F r ≤ Real.exp (logWeight A r)) :
    (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (1/(2*Real.pi*t)) *
      (∫⁻ r, ENNReal.ofReal (F r * Real.exp (-r^2/t) *
        spectralHeatDiagonal c b e (2*t) r) ∂radialMeasure)) ≠ ⊤ := by
  obtain ⟨M, k, hM, hk, hbound⟩ := actual_retained_diagonal_bound hc hA b e he F hF0 hFb
  let H := fun t : ℝ => M/(2*Real.pi) *
    (t ^ (-5 : ℝ) * Real.exp (-k * t ^ (-3/5 : ℝ)))
  have hI : IntegrableOn H (Ioc 0 T) := by
    simpa only [show (-(3/5) : ℝ) = -3/5 by norm_num] using
      (UV.FurtherBoundaryCollar.stretched_exponential_integrableOn
        (a := 3/5) (T := T) (by norm_num) hk 5).const_mul (M/(2*Real.pi))
  have hpos : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), 0 ≤ H t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    dsimp [H]
    positivity
  have hfin : (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (H t)) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI hpos]
    exact ENNReal.ofReal_ne_top
  apply ne_top_of_le_ne_top hfin
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  have hrad := radial_lintegral_le_constant (fun r hr =>
    ENNReal.ofReal_le_ofReal (hbound t ht.1 r hr))
  apply (mul_le_mul_left' hrad (ENNReal.ofReal (1/(2*Real.pi*t)))).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(2*Real.pi*t))]
  congr 1
  dsimp [H]
  rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg ht.1.le, Real.rpow_natCast]
  field_simp [ht.1.ne', Real.pi_ne_zero]

theorem exists_actual_joint_retained_collar {ι : Type*} {c A : ℝ}
    (hc : 0 < c) (hA : 0 < A)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (F : ℝ → ℝ) (hF : AEStronglyMeasurable F radialMeasure)
    (hF0 : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ F r)
    (hFb : ∀ r ∈ Ioc (0 : ℝ) 1, F r ≤ Real.exp (logWeight A r)) :
    ∃ R : ℝ → ComplexRadialL2 →L[ℂ] ComplexRadialL2,
      (∀ t : ℝ, 0 < t →
        (∀ x, ∀ᵐ r ∂radialMeasure, R t x r =
          weightedCollarMultiplier F t r * complexRadialHeat hc b e he t x r) ∧
        Summable (fun i => ‖R t (complexRadialBasis b i)‖^2) ∧
        collarHSSq (complexRadialBasis b) (R t) =
          ∫⁻ r, ENNReal.ofReal (F r * Real.exp (-r^2/t) *
            spectralHeatDiagonal c b e (2*t) r) ∂radialMeasure) ∧
      ∀ T : ℝ, (∫⁻ t in Ioc (0 : ℝ) T,
        ENNReal.ofReal (1/(2*Real.pi*t)) * collarHSSq (complexRadialBasis b) (R t)) ≠ ⊤ := by
  classical
  let R := fun t : ℝ => if ht : 0 < t then
    Classical.choose (exists_actual_retained_collar hc hA ht b e he F hF hF0 hFb) else 0
  have hR (t : ℝ) (ht : 0 < t) :
      (∀ x, ∀ᵐ r ∂radialMeasure, R t x r =
        weightedCollarMultiplier F t r * complexRadialHeat hc b e he t x r) ∧
      Summable (fun i => ‖R t (complexRadialBasis b i)‖^2) ∧
      collarHSSq (complexRadialBasis b) (R t) =
        ∫⁻ r, ENNReal.ofReal (F r * Real.exp (-r^2/t) *
          spectralHeatDiagonal c b e (2*t) r) ∂radialMeasure := by
    simpa only [R, dif_pos ht] using
      Classical.choose_spec (exists_actual_retained_collar hc hA ht b e he F hF hF0 hFb)
  refine ⟨R, hR, ?_⟩
  intro T
  have h := actual_retained_diagonal_joint_finite (T := T) hc hA b e he F hF0 hFb
  convert h using 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [(hR t ht.1).2.2]

end UV.ExpandedRadialOperator

end JointCollar


/-! ## ExpandedRadialOperatorHeatRepresentation -/

/-! The constructed heat rows represent the actual heat operator on
every L² input. Basis-column identities extend by closedness of the
pointwise row-pairing graph, using an almost-everywhere convergent
subsequence of each L²-convergent sequence. -/

noncomputable section HeatRepresentation

open Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem row_pairing_graph_closed {X H : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] Lp ℂ 2 μ) (row : X → H) :
    IsClosed {f : H | ∀ᵐ r ∂μ, T f r = ⟪row r, f⟫_ℂ} := by
  apply IsSeqClosed.isClosed
  intro u f hu hf
  obtain ⟨s, hs, hS⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (T.continuous.continuousAt.tendsto.comp hf)).exists_seq_tendsto_ae
  have hEq : ∀ᵐ r ∂μ, ∀ n : ℕ, T (u (s n)) r = ⟪row r, u (s n)⟫_ℂ :=
    ae_all_iff.mpr (fun n => hu (s n))
  filter_upwards [hS, hEq] with r hr he
  have hinner : Tendsto (fun n => ⟪row r, u (s n)⟫_ℂ) atTop
      (𝓝 ⟪row r, f⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (hf.comp hs.tendsto_atTop)
  exact tendsto_nhds_unique hr
    (hinner.congr' (Eventually.of_forall (fun n => (he n).symm)))

theorem operator_row_representation_of_basis {X H ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] Lp ℂ 2 μ) (row : X → H)
    (hcol : ∀ i, ∀ᵐ r ∂μ, T (b i) r = ⟪row r, b i⟫_ℂ) :
    ∀ f : H, ∀ᵐ r ∂μ, T f r = ⟪row r, f⟫_ℂ := by
  let M : Submodule ℂ H := {
    carrier := {f | ∀ᵐ r ∂μ, T f r = ⟪row r, f⟫_ℂ}
    zero_mem' := by
      change ∀ᵐ r ∂μ, T 0 r = ⟪row r, (0 : H)⟫_ℂ
      simp only [map_zero, inner_zero_right]
      exact Lp.coeFn_zero ℂ 2 μ
    add_mem' := by
      intro f g hf hg
      change ∀ᵐ r ∂μ, T (f+g) r = ⟪row r, f+g⟫_ℂ
      simp only [map_add]
      filter_upwards [Lp.coeFn_add (T f) (T g), hf, hg] with r ha hfr hgr
      rw [ha, Pi.add_apply, hfr, hgr, inner_add_right]
    smul_mem' := by
      intro z f hf
      change ∀ᵐ r ∂μ, T (z • f) r = ⟪row r, z • f⟫_ℂ
      simp only [map_smul]
      filter_upwards [Lp.coeFn_smul z (T f), hf] with r hs hr
      rw [hs, Pi.smul_apply, hr, inner_smul_right, smul_eq_mul] }
  have hspan : Submodule.span ℂ (Set.range b) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hcol i
  have hM : IsClosed (M : Set H) := row_pairing_graph_closed T row
  have h := (Submodule.span ℂ (Set.range b)).topologicalClosure_minimal hspan hM
  rw [b.dense_span] at h
  exact fun f => h (Submodule.mem_top : f ∈ (⊤ : Submodule ℂ H))

theorem complexRadialHeat_coe {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t)
    (f : ComplexRadialL2) :
    ∀ᵐ r ∂radialMeasure, complexRadialHeat hc b e he t f r =
      ⟪complexHeatRow hc b e he ht r, f⟫_ℂ :=
  operator_row_representation_of_basis (complexRadialBasis b) _ _
    (complexRadialHeat_column_coe hc b e he ht) f

end UV.ExpandedRadialOperator

end HeatRepresentation


/-! ## ExpandedRadialOperatorHeatGenerator -/

/-! The strong right generator of the constructed complex heat
semigroup is the negative of the actual singular radial operator on
its actual domain. Thus the spectral family is tied to the operator,
rather than being an unrelated diagonal family. -/

noncomputable section HeatGenerator

open Set Filter
open UV.CollarEigenmode
open scoped Topology InnerProductSpace

namespace UV.ExpandedRadialOperator

def normalizedHeatSlope (rate t : ℝ) : ℝ :=
  if 0 < t then (Real.exp (-(t*rate)) - 1)/(t*rate) else -1

theorem normalizedHeatSlope_bound {rate : ℝ} (hrate : 0 < rate) (t : ℝ) :
    |normalizedHeatSlope rate t| ≤ 1 := by
  unfold normalizedHeatSlope
  split_ifs with ht
  · have hp : 0 < t*rate := mul_pos ht hrate
    have hlow := Real.add_one_le_exp (-(t*rate))
    have hhigh : Real.exp (-(t*rate)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ hp).mpr
      linarith
    · apply (div_le_iff₀ hp).mpr
      linarith
  · norm_num

theorem normalizedHeatSlope_tendsto {rate : ℝ} (hrate : 0 < rate) :
    Tendsto (normalizedHeatSlope rate) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-(t*rate))) (-rate) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).mul_const rate).neg.exp) using 1
    simp
  have hs : Tendsto (fun t : ℝ => (Real.exp (-(t*rate)) - 1)/t)
      (𝓝[>] (0 : ℝ)) (𝓝 (-rate)) := by
    have hslope := hd.tendsto_slope_zero_right
    simp only [zero_add, zero_mul, neg_zero, Real.exp_zero, smul_eq_mul] at hslope
    simpa only [div_eq_mul_inv, mul_comm] using hslope
  have h := hs.div_const rate
  have hz : -rate/rate = (-1 : ℝ) := by field_simp [hrate.ne']
  rw [hz] at h
  apply (tendsto_congr' ?_).mpr h
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [normalizedHeatSlope, if_pos ht, div_div]

private theorem negative_identity_multiplier {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (x : E) :
    spectralMultiplier b (fun _ => (-1 : ℂ)) (fun _ => by norm_num) x = -x := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [spectralMultiplier_repr, map_neg, lp.coeFn_neg, Pi.neg_apply]
  ring

theorem complexRadialHeat_generator {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (u : (complexRadialOperator hc).domain) :
    Tendsto (fun t : ℝ => t⁻¹ •
      (complexRadialHeat hc b e he t (u : ComplexRadialL2) - (u : ComplexRadialL2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-complexRadialOperator hc u)) := by
  let B := complexRadialBasis b
  have hp (i : ι) : 0 < e i :=
    greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  let w (t : ℝ) (i : ι) : ℂ := normalizedHeatSlope ((e i)⁻¹) t
  have hw (t : ℝ) (i : ι) : ‖w t i‖ ≤ 1 := by
    simpa only [w, Complex.norm_real, Real.norm_eq_abs] using
      normalizedHeatSlope_bound (inv_pos.mpr (hp i)) t
  have hlim (i : ι) : Tendsto (fun t => w t i) (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℂ)) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (normalizedHeatSlope_tendsto (inv_pos.mpr (hp i)))
    simpa only [w, Function.comp_def, Complex.ofReal_neg, Complex.ofReal_one] using h
  have hm := spectralMultiplier_tendsto B w (fun _ => (-1 : ℂ)) hw
    (fun _ => by norm_num) hlim (complexRadialOperator hc u)
  rw [negative_identity_multiplier] at hm
  have hq : (fun t : ℝ => t⁻¹ •
      (complexRadialHeat hc b e he t (u : ComplexRadialL2) - (u : ComplexRadialL2))) =ᶠ[𝓝[>] 0]
        (fun t => spectralMultiplier B (w t) (hw t) (complexRadialOperator hc u)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    apply B.repr.injective
    apply lp.ext
    funext i
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_sub, lp.coeFn_sub, Pi.sub_apply,
      spectralMultiplier_repr]
    change ((t⁻¹ : ℝ) : ℂ) *
      ((complexRadialBasis b).repr (complexRadialHeat hc b e he t (u : ComplexRadialL2)) i -
        (complexRadialBasis b).repr (u : ComplexRadialL2) i) = _
    rw [complexRadialHeat_repr, heatCoefficient_of_nonneg _ ht.le,
      complexRadialOperator_basis_coeff hc (complexRadialBasis b) e
        (fun i => (hp i).ne') (complexGreen_basis hc b e he) u i]
    simp only [w, normalizedHeatSlope, if_pos ht, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [ht.ne', (hp i).ne']
  exact (tendsto_congr' hq).mpr hm

end UV.ExpandedRadialOperator

end HeatGenerator


/-! ## ExpandedCollarDeterminantEnvelope -/

/-! The manuscript's logarithmic determinant envelope implies the
precise weight bound used by the actual radial heat construction. -/

noncomputable section CollarDeterminantEnvelope
open Set Real
open UV.FurtherBoundaryEnvelope UV.CollarEigenmode

namespace UV.ExpandedCollarEnvelope

theorem logEnvelope_le_logWeight (C N : ℝ) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    logEnvelope C N r ≤ logWeight (2 * |C| + |N| + 1) r := by
  let Q : ℝ := (1 - log r) ^ 3 / r ^ 2
  have hlog : log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
  have hL : 1 ≤ 1 - log r := by linarith
  have hP : 1 ≤ (1 - log r) ^ 3 := one_le_pow₀ hL
  have hPl : -log r ≤ (1 - log r) ^ 3 := by
    have h := pow_le_pow_right₀ hL (show 1 ≤ (3 : ℕ) by decide)
    simp only [pow_one] at h
    linarith
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2
  have hd : 0 < r ^ 2 := pow_pos hr.1 _
  have hQ : 1 ≤ Q := (le_div_iff₀ hd).mpr (by simpa using hr2.trans hP)
  have hPQ : (1 - log r) ^ 3 ≤ Q :=
    (le_div_iff₀ hd).mpr (mul_le_of_le_one_right (by positivity) hr2)
  have hlogQ : -log r ≤ Q := hPl.trans hPQ
  have he : logEnvelope C N r = C * (1 + Q) + N * (-log r) := by
    simp only [logEnvelope, abs_of_nonpos hlog, Q]
    ring
  rw [he]
  calc
    _ ≤ |C| * (1 + Q) + |N| * (-log r) := add_le_add
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
      (mul_le_mul_of_nonneg_right (le_abs_self N) (neg_nonneg.mpr hlog))
    _ ≤ |C| * (Q + Q) + |N| * Q := add_le_add
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C))
      (mul_le_mul_of_nonneg_left hlogQ (abs_nonneg N))
    _ = (2 * |C| + |N|) * Q := by ring
    _ ≤ (2 * |C| + |N| + 1) * Q := by nlinarith
    _ = logWeight (2 * |C| + |N| + 1) r := by dsimp [Q, logWeight]; ring

theorem source_envelope_implies_heat_weight (C N : ℝ) (F : ℝ → ℝ)
    (hF : ∀ r ∈ Ioc 0 1, F r ≤ exp (logEnvelope C N r)) :
    ∃ A > 0, ∀ r ∈ Ioc 0 1, F r ≤ exp (logWeight A r) := by
  refine ⟨2 * |C| + |N| + 1, by positivity, ?_⟩
  intro r hr
  exact (hF r hr).trans (Real.exp_le_exp.mpr (logEnvelope_le_logWeight C N hr))

theorem weighted_determinant_envelope (Z : ℝ → ℝ) (C N : ℝ)
    (hZ : ∀ r ∈ Ioc 0 1, 0 < Z r)
    (hlogZ : ∀ r ∈ Ioc 0 1,
      log (Z r) ≤ C * (1 + (1 + |log r|) ^ 3 / r ^ 2)) :
    ∀ r ∈ Ioc 0 1, r ^ (-N) * Z r ≤ exp (logEnvelope C N r) := by
  intro r hr
  rw [Real.rpow_def_of_pos hr.1, ← Real.exp_log (hZ r hr), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hL := hlogZ r hr
  rw [abs_of_nonpos (Real.log_nonpos hr.1.le hr.2)] at hL
  rw [logEnvelope, abs_of_nonpos (Real.log_nonpos hr.1.le hr.2)]
  nlinarith

end UV.ExpandedCollarEnvelope

end CollarDeterminantEnvelope
