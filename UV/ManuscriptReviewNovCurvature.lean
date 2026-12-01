import UV.ContinueRoughCurvatureDuration

/-! The neutral Fourier route tests the angular-mean hypothesis on Gaussian
curvature in the quartic collar. Each simultaneous dyadic shell costs a
fixed positive amount whenever the mean stays away from zero at the tip. -/

noncomputable section
open MeasureTheory Set Real Finset Filter
open scoped ENNReal Function
namespace UV.RoughCurvature

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev Index (n : ℕ) := Fin (n + 1)
private def shell (n : ℕ) (A : ℝ) : Set (Index n → ℝ) :=
  Set.pi univ (fun _ => Ico A (2 * A))
private def angularSum {n : ℕ} (b : Index n → ℝ → AngularProfile) (z : Index n → ℝ) :=
  ∑' k : Index n → ℤ, ENNReal.ofReal (collarCyclicWeight z (fun i => fourierCoeff (b i (z i))) k)

/-- Lower bound before integrating the radii. It keeps one actual route
with all angular momenta zero. -/
private theorem shell_lower {n : ℕ} (b : Index n → ℝ → AngularProfile)
    {c A : ℝ} (hc : 0 < c) (hA : 1 ≤ A)
    {z : Index n → ℝ} (hz : z ∈ shell n A)
    (hb : ∀ i, c ≤ ‖fourierCoeff (b i (z i)) 0‖) :
    ENNReal.ofReal ((c / (49 * A)) ^ (n + 1)) ≤ angularSum b z := by
  have hpos := zero_lt_one.trans_le hA
  have hzShell (i) := hz i (Set.mem_univ i)
  have weight (i) : (7 * A)⁻¹ ^ 2 ≤ collarVertexWeight (z i) := by
    have s : 0 < 1 + 3 * z i := by linarith [(hzShell i).1]
    have d : 1 + 3 * z i ≤ 7 * A := by linarith [(hzShell i).2]
    rw [collarVertexWeight, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg s.le, Real.rpow_natCast, inv_pow]
    exact inv_anti₀ (sq_pos_of_pos s) (pow_le_pow_left₀ s.le d 2)
  have single (i) : c / (49 * A) ≤
      collarVertexWeight (z i) * ‖fourierCoeff (b i (z i)) 0‖ * min (z i) (z (i + 1)) := by
    calc c / (49 * A) = ((7 * A)⁻¹ ^ 2 * c) * A := by field_simp; ring
         _ ≤ _ := by
           have hw := (sq_nonneg _).trans (weight i)
           exact mul_le_mul (mul_le_mul (weight i) (hb i) hc.le hw)
             (le_min (hzShell i).1 (hzShell (i + 1)).1) hpos.le (mul_nonneg hw (norm_nonneg _))
  apply le_trans _ (ENNReal.le_tsum (f := fun k : Index n → ℤ => ENNReal.ofReal (collarCyclicWeight z
    (fun i => fourierCoeff (b i (z i))) k)) (fun _ => 0))
  apply ENNReal.ofReal_le_ofReal
  unfold collarCyclicWeight
  simpa [collarModeGreen, Index, div_pow] using Finset.prod_le_prod (s := Finset.univ)
    (fun _ _ => (div_pos hc (by positivity : 0 < 49 * A)).le) (fun i _ => single i)

/-- The absolute Green-word cost is infinite at every positive order when
every vertex has a zeroth Fourier coefficient bounded away from zero almost everywhere near
the tip. The other angular coefficients are unrestricted. -/
theorem neutral_curvature_tip_diverges {n : ℕ}
    (b : Fin (n + 1) → ℝ → AngularProfile) {c T : ℝ} (hc : 0 < c)
    (hb : ∀ i, ∀ᵐ z ∂collarPositiveMeasure, T ≤ z → c ≤ ‖fourierCoeff (b i z) 0‖) :
    roughCurvatureCost b = ⊤ := by
  let A := fun j : ℕ => (2 : ℝ) ^ j * max 1 T
  have a1 (j) : 1 ≤ A j := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left ..)
  have aT (j) : T ≤ A j := (le_max_right 1 T).trans (le_mul_of_one_le_left
    (by positivity : 0 ≤ max (1 : ℝ) T) (one_le_pow₀ (by norm_num)))
  let μ := Measure.pi (fun _ : Index n => collarPositiveMeasure)
  have hmean : ∀ᵐ z ∂μ, ∀ i, T ≤ z i → c ≤ ‖fourierCoeff (b i (z i)) 0‖ := by
    apply ae_all_iff.mpr
    intro i
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Index n => collarPositiveMeasure) (i := i) (hb i)
  have hm (j) : MeasurableSet (shell n (A j)) := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have disLt {j k : ℕ} (hjk : j < k) : Disjoint (shell n (A j)) (shell n (A k)) := by
    apply Set.disjoint_left.mpr
    intro z hj hk
    have sep : 2 * A j ≤ A k := by
      dsimp [A]
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjk) (by positivity)
    exact (not_lt_of_ge ((hk 0 (Set.mem_univ (0 : Index n))).1.trans' sep)) (hj 0 (Set.mem_univ 0)).2
  have dis : Pairwise (Disjoint on fun j => shell n (A j)) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact disLt h
    · exact (disLt h).symm
  have vol (j) : μ (shell n (A j)) = ENNReal.ofReal ((A j) ^ (n + 1)) := by
    rw [shell, Measure.pi_pi]
    have each : collarPositiveMeasure (Ico (A j) (2 * A j)) = ENNReal.ofReal (A j) := by
      have sub : Ico (A j) (2 * A j) ⊆ Ioi 0 := fun v hv => (zero_lt_one.trans_le (a1 j)).trans_le hv.1
      rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr sub, Real.volume_Ico]
      ring_nf
    simp [each, Index, ENNReal.ofReal_pow (zero_lt_one.trans_le (a1 j)).le]
  have lower (j) : ENNReal.ofReal ((c / 49) ^ (n + 1)) ≤
      ∫⁻ z in shell n (A j), angularSum b z ∂μ := by
    have hpos := zero_lt_one.trans_le (a1 j)
    calc
      _ = ENNReal.ofReal ((c / (49 * A j)) ^ (n + 1)) * μ (shell n (A j)) := by
        rw [vol, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 2
        field_simp
      _ = ∫⁻ _ in shell n (A j), ENNReal.ofReal ((c / (49 * A j)) ^ (n + 1)) ∂μ := by simp
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hm j), ae_restrict_of_ae hmean] with z hz hmeanZ
        exact shell_lower b hc (a1 j) hz (fun i => hmeanZ i ((aT j).trans (hz i (mem_univ i)).1))
  have bound := (ENNReal.tsum_le_tsum lower).trans ((lintegral_iUnion (μ := μ) (s := fun j => shell n (A j))
    hm dis (angularSum b)).ge.trans (setLIntegral_le_lintegral _ _))
  have top : (∑' _ : ℕ, ENNReal.ofReal ((c / 49) ^ (n + 1))) = ⊤ := by
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  rw [top] at bound
  exact top_unique bound

/-- For the bare curvature vertex, the radial factor is already in
`collarVertexWeight` and the angular multiplier is identically `-12`. -/
theorem bare_gaussian_curvature_diverges (n : ℕ) :
    roughCurvatureCost (n := n) (fun _ _ => Lp.const 2 _ (-12 : ℂ)) = ⊤ := by
  refine neutral_curvature_tip_diverges (n := n) (fun _ _ => Lp.const 2 _ (-12 : ℂ))
    (c := ‖(-12 : ℂ)‖) (T := 0) (norm_pos_iff.mpr (by norm_num)) ?_
  intro i
  apply Eventually.of_forall
  intro z hz
  have h : fourierCoeff (Lp.const 2 (AddCircle.haarAddCircle (T := 2 * π)) (-12 : ℂ)) 0 = -12 := by
    rw [fourierCoeff]
    simp only [neg_zero, fourier_zero, one_smul]
    rw [integral_congr_ae (Lp.coeFn_const 2 _ _)]
    change (∫ _ : AddCircle (2 * π), (-12 : ℂ) ∂AddCircle.haarAddCircle) = -12
    simp
  exact le_of_eq (congrArg norm h.symm)

/-- For positive duration kernels with the stated Green integral, the same
neutral route forces the absolute proper-time cost to be infinite. -/
theorem neutral_curvature_proper_tip_diverges {n : ℕ}
    (b : Fin (n + 1) → ℝ → AngularProfile) {c T : ℝ} (hc : 0 < c)
    (hb : ∀ i, ∀ᵐ z ∂collarPositiveMeasure, T ≤ z → c ≤ ‖fourierCoeff (b i z) 0‖)
    (K : ℤ → ℝ → ℝ → ℝ → ℝ≥0∞) (hK : ∀ j z w, Measurable (K j z w))
    (hG : ∀ j z w, 0 < z → 0 < w →
      (∫⁻ u, K j z w u ∂collarPositiveMeasure) = ENNReal.ofReal (collarModeGreen j z w)) :
    roughCurvatureProperCost b K = ⊤ := by
  rw [rough_curvature_proper_eq_green b K hK hG, neutral_curvature_tip_diverges b hc hb]

end UV.RoughCurvature
