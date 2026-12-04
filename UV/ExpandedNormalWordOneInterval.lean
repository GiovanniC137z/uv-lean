import UV.ExpandedNormalWordHeatAssembly
import UV.ExpandedRadialOperatorHeatTrace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Fin

/-! The actual one-insertion divergence and all-length scalar-word criterion.
The original annulus and spectral-trace drafts are preserved in isolated
sections. This source remains uncompiled until its ordinary strict gate passes. -/

noncomputable section

namespace UV.ExpandedNormalWord

section ActualAnnulusCells

open Real MeasureTheory Set Filter UV.RoughCurvature UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped BigOperators InnerProductSpace

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

def annulusCellWidth (n : ℕ) : ℝ := (16 * ((n + 1 : ℕ) : ℝ))⁻¹

def annulusCellLeft (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  1 / 2 + (i.val : ℝ) * annulusCellWidth n

def annulusCell (n : ℕ) (i : Fin (n + 1)) : Set ℝ :=
  Ico (annulusCellLeft n i) (annulusCellLeft n i + annulusCellWidth n)

theorem annulusCellWidth_pos (n : ℕ) : 0 < annulusCellWidth n := by
  unfold annulusCellWidth
  positivity

theorem annulusCellWidth_total (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * annulusCellWidth n = 1 / 16 := by
  unfold annulusCellWidth
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem annulusCell_bounds (n : ℕ) (i : Fin (n + 1)) {r : ℝ}
    (hr : r ∈ annulusCell n i) : 1 / 2 ≤ r ∧ r < 9 / 16 := by
  have hw := annulusCellWidth_pos n
  have hi : (i.val : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hip : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hprod := mul_le_mul_of_nonneg_right hi hw.le
  have htotal := annulusCellWidth_total n
  change 1 / 2 + (i.val : ℝ) * annulusCellWidth n ≤ r ∧
    r < 1 / 2 + (i.val : ℝ) * annulusCellWidth n + annulusCellWidth n at hr
  constructor
  · nlinarith [mul_nonneg hip hw.le]
  · nlinarith

theorem annulusCell_subset_Ioo (n : ℕ) (i : Fin (n + 1)) :
    annulusCell n i ⊆ Ioo (0 : ℝ) 1 := by
  intro r hr
  have h := annulusCell_bounds n i hr
  constructor <;> linarith

theorem annulusCell_subset_Ioc (n : ℕ) (i : Fin (n + 1)) :
    annulusCell n i ⊆ Ioc (0 : ℝ) 1 := by
  intro r hr
  have h := annulusCell_subset_Ioo n i hr
  exact ⟨h.1, h.2.le⟩

theorem measurableSet_annulusCell (n : ℕ) (i : Fin (n + 1)) :
    MeasurableSet (annulusCell n i) := measurableSet_Ico

theorem annulusCells_disjoint (n : ℕ) :
    Pairwise (fun i j : Fin (n + 1) => Disjoint (annulusCell n i) (annulusCell n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro r hi hj
  have hw := (annulusCellWidth_pos n).le
  change 1 / 2 + (i.val : ℝ) * annulusCellWidth n ≤ r ∧
    r < 1 / 2 + (i.val : ℝ) * annulusCellWidth n + annulusCellWidth n at hi
  change 1 / 2 + (j.val : ℝ) * annulusCellWidth n ≤ r ∧
    r < 1 / 2 + (j.val : ℝ) * annulusCellWidth n + annulusCellWidth n at hj
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h | h
  · have hcast : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have hprod := mul_le_mul_of_nonneg_right hcast hw
    nlinarith
  · have hcast : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have hprod := mul_le_mul_of_nonneg_right hcast hw
    nlinarith

theorem annulusCell_measure (n : ℕ) (i : Fin (n + 1)) :
    radialMeasure (annulusCell n i) = ENNReal.ofReal (annulusCellWidth n) := by
  rw [radialMeasure, Measure.restrict_apply (measurableSet_annulusCell n i),
    inter_eq_left.mpr (annulusCell_subset_Ioc n i)]
  unfold annulusCell
  rw [Real.volume_Ico]
  congr 1
  ring

theorem annulusCell_measureReal (n : ℕ) (i : Fin (n + 1)) :
    radialMeasure.real (annulusCell n i) = annulusCellWidth n := by
  rw [measureReal_def, annulusCell_measure,
    ENNReal.toReal_ofReal (annulusCellWidth_pos n).le]

theorem annulusCell_measure_ne_top (n : ℕ) (i : Fin (n + 1)) :
    radialMeasure (annulusCell n i) ≠ ⊤ := by
  rw [annulusCell_measure]
  exact ENNReal.ofReal_ne_top

theorem collarDepth_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt collarDepth (-(r ^ 4)⁻¹) r := by
  convert ((((hasDerivAt_id r).pow 3).inv (pow_ne_zero _ hr.ne')).sub_const 1).div_const 3
    using 1
  simp only [Pi.pow_apply, id_eq]
  field_simp [hr.ne']
  ring

theorem collarDepth_annulus_lipschitz {r s : ℝ}
    (hr : r ∈ Icc (1 / 2 : ℝ) 1) (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    |collarDepth r - collarDepth s| ≤ 16 * |r - s| := by
  have hd (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
      HasDerivWithinAt collarDepth (-(x ^ 4)⁻¹) (Icc (1 / 2 : ℝ) 1) x :=
    (collarDepth_hasDerivAt (by linarith [hx.1])).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 1) : ‖-(x ^ 4)⁻¹‖ ≤ 16 := by
    have hxpos : 0 < x := by linarith [hx.1]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hx.1 4
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hxpos 4)),
      inv_le_comm₀ (pow_pos hxpos 4) (by norm_num : (0 : ℝ) < 16)]
    nlinarith
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _) hs hr

theorem annulusCell_depth_lower (n : ℕ) (i : Fin (n + 1)) {r : ℝ}
    (hr : r ∈ annulusCell n i) : 1 ≤ collarDepth r := by
  have hb := annulusCell_bounds n i hr
  have hrpos : 0 < r := by linarith
  have hpow := pow_le_pow_left₀ hrpos.le (show r ≤ (9 / 16 : ℝ) from hb.2.le) 3
  have hsmall : r ^ 3 ≤ (1 / 4 : ℝ) := by norm_num at hpow; linarith
  have hinv : (4 : ℝ) ≤ (r ^ 3)⁻¹ := by
    simpa only [inv_div, div_one] using inv_anti₀ (pow_pos hrpos 3) hsmall
  unfold collarDepth
  linarith

theorem annulusCell_depth_difference (n : ℕ) (i : Fin (n + 1)) {r s : ℝ}
    (hr : r ∈ annulusCell n i) (hs : s ∈ annulusCell n i) :
    ((n + 1 : ℕ) : ℝ) * |collarDepth r - collarDepth s| ≤ 1 := by
  have hrb := annulusCell_bounds n i hr
  have hsb := annulusCell_bounds n i hs
  have hd := collarDepth_annulus_lipschitz
    (show r ∈ Icc (1 / 2 : ℝ) 1 from ⟨hrb.1, by linarith⟩)
    (show s ∈ Icc (1 / 2 : ℝ) 1 from ⟨hsb.1, by linarith⟩)
  have hdiff : |r - s| ≤ annulusCellWidth n := by
    change annulusCellLeft n i ≤ r ∧ r < annulusCellLeft n i + annulusCellWidth n at hr
    change annulusCellLeft n i ≤ s ∧ s < annulusCellLeft n i + annulusCellWidth n at hs
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hdiff (by norm_num))) hn
  have htotal := annulusCellWidth_total n
  nlinarith

def annulusMode (n : ℕ) : ℤ := (n + 1 : ℕ)

theorem annulusMode_ne_zero (n : ℕ) : annulusMode n ≠ 0 := by
  unfold annulusMode
  exact_mod_cast Nat.succ_ne_zero n

theorem annulusMode_abs (n : ℕ) : |(annulusMode n : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
  unfold annulusMode
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]

def annulusGreenConstant : ℝ := exp (-1) * (1 - exp (-2)) / 32

theorem annulusGreenConstant_pos : 0 < annulusGreenConstant := by
  unfold annulusGreenConstant
  exact div_pos (mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))))
    (by norm_num)

theorem annulusCell_Green_lower (n : ℕ) (i : Fin (n + 1)) {r s : ℝ}
    (hr : r ∈ annulusCell n i) (hs : s ∈ annulusCell n i) :
    annulusGreenConstant / ((n + 1 : ℕ) : ℝ) ≤ modeRadialGreen (annulusMode n) r s := by
  have hrb := annulusCell_bounds n i hr
  have hsb := annulusCell_bounds n i hs
  have hrpos : 0 < r := by linarith
  have hspos : 0 < s := by linarith
  have hzr := annulusCell_depth_lower n i hr
  have hzs := annulusCell_depth_lower n i hs
  have hdiff := annulusCell_depth_difference n i hr hs
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have he : exp (-1) ≤ exp (-((n + 1 : ℕ) : ℝ) * |collarDepth r - collarDepth s|) :=
    exp_le_exp.mpr (by linarith)
  have ht : 1 - exp (-2) ≤
      1 - exp (-2 * ((n + 1 : ℕ) : ℝ) * min (collarDepth r) (collarDepth s)) := by
    have hm : 1 ≤ min (collarDepth r) (collarDepth s) := le_min hzr hzs
    have he' : exp (-2 * ((n + 1 : ℕ) : ℝ) * min (collarDepth r) (collarDepth s)) ≤ exp (-2) := by
      apply exp_le_exp.mpr
      nlinarith
    linarith
  have hbase : 0 ≤ 1 - exp (-2) := (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))).le
  have hg : exp (-1) / (2 * ((n + 1 : ℕ) : ℝ)) * (1 - exp (-2)) ≤
      collarModeGreen (annulusMode n) (collarDepth r) (collarDepth s) := by
    rw [collarModeGreen_charged_factorization _ (annulusMode_ne_zero n), annulusMode_abs]
    exact mul_le_mul (div_le_div_of_nonneg_right he (by positivity)) ht hbase
      (div_nonneg (exp_pos _).le (by positivity))
  have hrs : (1 / 16 : ℝ) ≤ r ^ 2 * s ^ 2 := by
    have hr2 : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith
    have hs2 : (1 / 4 : ℝ) ≤ s ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (sub_nonneg.mpr hs2)]
  rw [modeRadialGreen_exact _ hrpos hspos]
  calc
    _ = (1 / 16 : ℝ) *
        (exp (-1) / (2 * ((n + 1 : ℕ) : ℝ)) * (1 - exp (-2))) := by
      unfold annulusGreenConstant
      ring
    _ ≤ _ := mul_le_mul hrs hg
      (mul_nonneg (div_nonneg (exp_pos _).le (by positivity)) hbase)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))

def annulusCellAmplitude (n : ℕ) : ℝ := (sqrt (annulusCellWidth n))⁻¹

theorem annulusCellAmplitude_pos (n : ℕ) : 0 < annulusCellAmplitude n :=
  inv_pos.mpr (sqrt_pos.mpr (annulusCellWidth_pos n))

theorem annulusCellAmplitude_normalization (n : ℕ) :
    annulusCellAmplitude n ^ 2 * annulusCellWidth n = 1 := by
  unfold annulusCellAmplitude
  rw [inv_pow, sq_sqrt (annulusCellWidth_pos n).le,
    inv_mul_cancel₀ (annulusCellWidth_pos n).ne']

def annulusCellVector (n : ℕ) (i : Fin (n + 1)) : RealRadialL2 :=
  indicatorConstLp 2 (measurableSet_annulusCell n i) (annulusCell_measure_ne_top n i)
    (annulusCellAmplitude n)

theorem annulusCellVector_coe (n : ℕ) (i : Fin (n + 1)) :
    ∀ᵐ r ∂radialMeasure, annulusCellVector n i r =
      (annulusCell n i).indicator (fun _ => annulusCellAmplitude n) r :=
  indicatorConstLp_coeFn

theorem annulusCellVector_orthonormal (n : ℕ) : Orthonormal ℝ (annulusCellVector n) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  unfold annulusCellVector
  rw [L2.inner_indicatorConstLp_indicatorConstLp]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, Set.inter_self, annulusCell_measureReal]
    change annulusCellWidth n * (annulusCellAmplitude n * annulusCellAmplitude n) = 1
    nlinarith [annulusCellAmplitude_normalization n]
  · rw [if_neg hij, Set.disjoint_iff_inter_eq_empty.mp (annulusCells_disjoint n hij)]
    simp

def annulusChargedParameter (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) / 3

theorem annulusChargedParameter_pos (n : ℕ) : 0 < annulusChargedParameter n := by
  unfold annulusChargedParameter
  positivity

def annulusGreenOperator (n : ℕ) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  greenOperator (annulusChargedParameter_pos n)

def annulusKernel (n : ℕ) (r s : ℝ) : ℝ :=
  collarGreenKernel (annulusChargedParameter n) r s

theorem annulusKernel_measurable (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => annulusKernel n p.1 p.2) :=
  collarGreenKernel_measurable _

theorem annulusKernel_bound (n : ℕ) (r s : ℝ) :
    ‖annulusKernel n r s‖ ≤ (2 * ((n + 1 : ℕ) : ℝ))⁻¹ := by
  have hden : 6 * annulusChargedParameter n = 2 * ((n + 1 : ℕ) : ℝ) := by
    unfold annulusChargedParameter
    ring
  simpa only [annulusKernel, hden] using
    collarGreenKernel_bound (annulusChargedParameter_pos n) r s

theorem annulusGreenOperator_coe (n : ℕ) (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure,
      annulusGreenOperator n f r = ∫ s, annulusKernel n r s * f s ∂radialMeasure :=
  greenOperator_coe (annulusChargedParameter_pos n) f

theorem annulusCell_Kernel_lower (n : ℕ) (i : Fin (n + 1)) {r s : ℝ}
    (hr : r ∈ annulusCell n i) (hs : s ∈ annulusCell n i) :
    annulusGreenConstant / ((n + 1 : ℕ) : ℝ) ≤ annulusKernel n r s := by
  rw [annulusKernel, collarGreenKernel,
    if_pos ⟨annulusCell_subset_Ioc n i hr, annulusCell_subset_Ioc n i hs⟩]
  simpa only [modeRadialGreen, if_neg (annulusMode_ne_zero n), annulusMode_abs,
    annulusChargedParameter] using annulusCell_Green_lower n i hr hs

/-- The exact quadratic form of a normalized cell for an operator with
an actual integral representation. The representation is instantiated
below by the already-constructed singular Green operator. -/
theorem annulusCellVector_pair_eq (n : ℕ) (i : Fin (n + 1))
    (T : RealRadialL2 →L[ℝ] RealRadialL2) (K : ℝ → ℝ → ℝ)
    (hT : ∀ f : RealRadialL2, ∀ᵐ r ∂radialMeasure,
      T f r = ∫ s, K r s * f s ∂radialMeasure) :
    ⟪annulusCellVector n i, T (annulusCellVector n i)⟫_ℝ =
      annulusCellAmplitude n ^ 2 *
        ∫ r in annulusCell n i, ∫ s in annulusCell n i, K r s ∂radialMeasure ∂radialMeasure := by
  have hinner (r : ℝ) :
      (∫ s, K r s * annulusCellVector n i s ∂radialMeasure) =
        (∫ s in annulusCell n i, K r s ∂radialMeasure) * annulusCellAmplitude n := by
    calc
      _ = ∫ s, (annulusCell n i).indicator (fun s => K r s * annulusCellAmplitude n) s
          ∂radialMeasure := by
        apply integral_congr_ae
        filter_upwards [annulusCellVector_coe n i] with s hs
        rw [hs]
        by_cases hm : s ∈ annulusCell n i
        · simp only [Set.indicator_of_mem hm]
        · simp only [Set.indicator_of_notMem hm, mul_zero]
      _ = _ := by rw [integral_indicator (measurableSet_annulusCell n i), integral_mul_const]
  rw [show annulusCellVector n i =
    indicatorConstLp 2 (measurableSet_annulusCell n i) (annulusCell_measure_ne_top n i)
      (annulusCellAmplitude n) from rfl,
    L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ]
  calc
    _ = ∫ r in annulusCell n i,
        ((∫ s in annulusCell n i, K r s ∂radialMeasure) * annulusCellAmplitude n) *
          annulusCellAmplitude n ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (hT (annulusCellVector n i))] with r hr
      change T (annulusCellVector n i) r * annulusCellAmplitude n = _
      rw [hr, hinner]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with r
      ring

theorem annulusCellVector_pair_lower (n : ℕ) (i : Fin (n + 1))
    (T : RealRadialL2 →L[ℝ] RealRadialL2) (K : ℝ → ℝ → ℝ) (M κ : ℝ)
    (hT : ∀ f : RealRadialL2, ∀ᵐ r ∂radialMeasure,
      T f r = ∫ s, K r s * f s ∂radialMeasure)
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hBound : ∀ r s, ‖K r s‖ ≤ M)
    (hLower : ∀ r ∈ annulusCell n i, ∀ s ∈ annulusCell n i, κ ≤ K r s) :
    annulusCellWidth n * κ ≤ ⟪annulusCellVector n i, T (annulusCellVector n i)⟫_ℝ := by
  have hlocal (r : ℝ) : IntegrableOn (K r) (annulusCell n i) radialMeasure :=
    (integrable_const M).mono'
      (hK.comp (show Measurable (fun s : ℝ => (r, s)) from
        measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (hBound r))
  have hprod : Integrable (fun p : ℝ × ℝ => K p.1 p.2)
      ((radialMeasure.restrict (annulusCell n i)).prod
        (radialMeasure.restrict (annulusCell n i))) :=
    (integrable_const M).mono' hK.aestronglyMeasurable (Eventually.of_forall fun p => hBound p.1 p.2)
  have hinner (r : ℝ) (hr : r ∈ annulusCell n i) :
      annulusCellWidth n * κ ≤ ∫ s in annulusCell n i, K r s ∂radialMeasure := by
    have h := setIntegral_mono_on (integrable_const κ) (hlocal r)
      (measurableSet_annulusCell n i) (fun s hs => hLower r hr s hs)
    simpa only [setIntegral_const, smul_eq_mul, annulusCell_measureReal] using h
  have houter := setIntegral_mono_on (integrable_const (annulusCellWidth n * κ))
    hprod.integral_prod_left (measurableSet_annulusCell n i) hinner
  simp only [setIntegral_const, smul_eq_mul, annulusCell_measureReal] at houter
  rw [annulusCellVector_pair_eq n i T K hT]
  calc
    _ = annulusCellAmplitude n ^ 2 * (annulusCellWidth n * (annulusCellWidth n * κ)) := by
      rw [← mul_assoc, annulusCellAmplitude_normalization, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left houter (sq_nonneg _)

def annulusTraceConstant : ℝ := annulusGreenConstant / 16

theorem annulusTraceConstant_pos : 0 < annulusTraceConstant :=
  div_pos annulusGreenConstant_pos (by norm_num)

/-- A concrete finite orthonormal family witnesses the harmonic-size
trace lower bound for every positive integer angular mode. -/
theorem annulus_Green_trace_lower (n : ℕ) :
    annulusTraceConstant / ((n + 1 : ℕ) : ℝ) ≤
      ∑ i : Fin (n + 1), ⟪annulusCellVector n i,
        annulusGreenOperator n (annulusCellVector n i)⟫_ℝ := by
  calc
    _ = ∑ _i : Fin (n + 1),
        annulusCellWidth n * (annulusGreenConstant / ((n + 1 : ℕ) : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, annulusCellWidth_total]
      unfold annulusTraceConstant
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      annulusCellVector_pair_lower n i (annulusGreenOperator n) (annulusKernel n)
        (2 * ((n + 1 : ℕ) : ℝ))⁻¹ (annulusGreenConstant / ((n + 1 : ℕ) : ℝ))
        (annulusGreenOperator_coe n) (annulusKernel_measurable n) (annulusKernel_bound n)
        (fun _ hr _ hs => annulusCell_Kernel_lower n i hr hs)

theorem realRadialL2_norm_sq_integral (f : RealRadialL2) :
    ‖f‖ ^ 2 = ∫ r, ‖f r‖ ^ 2 ∂radialMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem annulusGreenRow_norm_sq_le (n : ℕ) (r : ℝ) :
    ‖greenRow (annulusChargedParameter_pos n) r‖ ^ 2 ≤
      ((2 * ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
  rw [realRadialL2_norm_sq_integral]
  calc
    _ ≤ ∫ _s : ℝ, ((2 * ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 ∂radialMeasure := by
      apply integral_mono_ae
        ((Lp.memLp (greenRow (annulusChargedParameter_pos n) r)).integrable_norm_pow
          (p := 2) (by norm_num)) (integrable_const _)
      filter_upwards [greenRow_coe (annulusChargedParameter_pos n) r] with s hs
      rw [hs]
      exact pow_le_pow_left₀ (norm_nonneg _) (annulusKernel_bound n r s) 2
    _ = _ := by simp [radialMeasure, measureReal_def]

/-- The actual charged Green operator has an O(j⁻²) square-column sum
on every finite orthonormal family, with an explicit uniform constant. -/
theorem annulusGreenOperator_finite_square_sum {ι : Type*} [Fintype ι]
    (n : ℕ) (u : ι → RealRadialL2) (hu : Orthonormal ℝ u) :
    (∑ i, ‖annulusGreenOperator n (u i)‖ ^ 2) ≤
      ((2 * ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
  classical
  have hcoeff : ∀ᵐ r ∂radialMeasure, ∀ i ∈ (Finset.univ : Finset ι),
      annulusGreenOperator n (u i) r =
        ⟪u i, greenRow (annulusChargedParameter_pos n) r⟫_ℝ := by
    apply (Filter.eventually_all_finset Finset.univ).mpr
    intro i _
    filter_upwards [annulusGreenOperator_coe n (u i)] with r hr
    exact hr.trans ((greenRow_pair (annulusChargedParameter_pos n) r (u i)).symm.trans
      (real_inner_comm _ _))
  calc
    _ = ∫ r, ∑ i, ‖annulusGreenOperator n (u i) r‖ ^ 2 ∂radialMeasure := by
      simp_rw [realRadialL2_norm_sq_integral]
      rw [integral_finset_sum _ (fun i _ =>
        (Lp.memLp (annulusGreenOperator n (u i))).integrable_norm_pow (p := 2) (by norm_num))]
    _ ≤ ∫ _r : ℝ, ((2 * ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 ∂radialMeasure := by
      apply integral_mono_ae
        (integrable_finset_sum Finset.univ fun i _ =>
          (Lp.memLp (annulusGreenOperator n (u i))).integrable_norm_pow (p := 2) (by norm_num))
        (integrable_const _)
      filter_upwards [hcoeff] with r hr
      rw [Finset.sum_congr rfl (fun i hi => congrArg (fun z : ℝ => ‖z‖ ^ 2) (hr i hi))]
      exact (hu.sum_inner_products_le (s := Finset.univ)
        (greenRow (annulusChargedParameter_pos n) r)).trans (annulusGreenRow_norm_sq_le n r)
    _ = _ := by simp [radialMeasure, measureReal_def]

/-- A bounded middle factor pays only the square-column cost. When the
middle factor is the actual first spectral heat multiplier, this is the
finite-duration harmonic trace lower bound. The present statement does
not identify an arbitrary middle factor with a heat tail. -/
theorem annulus_truncated_trace_lower (n : ℕ)
    (T : RealRadialL2 →L[ℝ] RealRadialL2) :
    annulusTraceConstant / ((n + 1 : ℕ) : ℝ) -
        ‖T‖ * ((2 * ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 ≤
      ∑ i : Fin (n + 1), ⟪annulusCellVector n i,
        annulusGreenOperator n (annulusCellVector n i) -
          annulusGreenOperator n (T (annulusGreenOperator n (annulusCellVector n i)))⟫_ℝ := by
  have hSym (i : Fin (n + 1)) :
      ⟪annulusCellVector n i,
        annulusGreenOperator n (T (annulusGreenOperator n (annulusCellVector n i)))⟫_ℝ =
      ⟪annulusGreenOperator n (annulusCellVector n i),
        T (annulusGreenOperator n (annulusCellVector n i))⟫_ℝ :=
    (greenOperator_symmetric (annulusChargedParameter_pos n) (annulusCellVector n i)
      (T (annulusGreenOperator n (annulusCellVector n i)))).symm
  have hpoint (i : Fin (n + 1)) :
      ⟪annulusCellVector n i,
        annulusGreenOperator n (T (annulusGreenOperator n (annulusCellVector n i)))⟫_ℝ ≤
      ‖T‖ * ‖annulusGreenOperator n (annulusCellVector n i)‖ ^ 2 := by
    rw [hSym]
    calc
      _ ≤ ‖annulusGreenOperator n (annulusCellVector n i)‖ *
          (‖T‖ * ‖annulusGreenOperator n (annulusCellVector n i)‖) :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
      _ = _ := by ring
  have htail :
      (∑ i : Fin (n + 1), ⟪annulusCellVector n i,
        annulusGreenOperator n (T (annulusGreenOperator n (annulusCellVector n i)))⟫_ℝ) ≤
      ‖T‖ * ((2 * ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
    calc
      _ ≤ ∑ i : Fin (n + 1), ‖T‖ * ‖annulusGreenOperator n (annulusCellVector n i)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hpoint i
      _ = ‖T‖ * ∑ i : Fin (n + 1), ‖annulusGreenOperator n (annulusCellVector n i)‖ ^ 2 :=
        (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (annulusGreenOperator_finite_square_sum n (annulusCellVector n)
          (annulusCellVector_orthonormal n)) (norm_nonneg T)
  simp_rw [inner_sub_right]
  rw [Finset.sum_sub_distrib]
  linarith [annulus_Green_trace_lower n]

/-- A summable square-order error cannot cancel a positive harmonic
lower bound. No eventual-sign or asymptotic notation is hidden here. -/
theorem not_summable_of_harmonic_minus_square (f : ℕ → ℝ) (c D : ℝ) (hc : 0 < c)
    (hLower : ∀ n, c / ((n + 1 : ℕ) : ℝ) - D / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ f n) :
    ¬Summable f := by
  intro hf
  have hsquare : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have herror : Summable (fun n : ℕ => D / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    simpa only [div_eq_mul_inv, one_mul] using hsquare.mul_left D
  have hharmonic : Summable (fun n : ℕ => c / ((n + 1 : ℕ) : ℝ)) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hf.add herror)
    intro n
    have h := hLower n
    linarith
  have hinv : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) :=
    (summable_mul_left_iff hc.ne').mp (by simpa only [div_eq_mul_inv] using hharmonic)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hinv)

theorem tsum_ofReal_eq_top_of_harmonic_minus_square (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (c D : ℝ) (hc : 0 < c)
    (hLower : ∀ n, c / ((n + 1 : ℕ) : ℝ) - D / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ f n) :
    (∑' n, ENNReal.ofReal (f n)) = ⊤ := by
  by_contra h
  have hs : Summable f := (ENNReal.summable_toReal h).congr fun n =>
    ENNReal.toReal_ofReal (hf n)
  exact not_summable_of_harmonic_minus_square f c D hc hLower hs

end ActualAnnulusCells

section ActualSpectralTrace

open Real UV.CollarEigenmode UV.ExpandedSpectralHeat
open scoped BigOperators ENNReal InnerProductSpace

section FiniteTrace

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite orthonormal trace is bounded by the sum of the actual
nonnegative diagonal eigenvalues. Parseval and finite Bessel supply the
comparison; the finite family need not be part of the eigenbasis. -/
theorem nonnegativeDiagonal_finite_trace_le (b : HilbertBasis ι ℝ H)
    (A : H →L[ℝ] H) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hdiag : ∀ x i, b.repr (A x) i = q i * b.repr x i) (hSum : Summable q)
    [Fintype κ] (u : κ → H) (hu : Orthonormal ℝ u) :
    (∑ k, ⟪u k, A (u k)⟫_ℝ) ≤ ∑' i, q i := by
  classical
  have hterm (x : H) :
      HasSum (fun i => q i * (b.repr x i) ^ 2) ⟪x, A x⟫_ℝ := by
    have hs : HasSum (fun i : ι => ⟪b.repr x i, b.repr (A x) i⟫_ℝ)
        ⟪b.repr x, b.repr (A x)⟫_ℝ :=
      lp.hasSum_inner (𝕜 := ℝ) (b.repr x) (b.repr (A x))
    rw [b.repr.inner_map_map] at hs
    apply hs.congr_fun
    intro i
    rw [hdiag x i]
    change q i * (b.repr x i) ^ 2 = (q i * b.repr x i) * b.repr x i
    ring
  simp_rw [← (hterm _).tsum_eq]
  rw [← Summable.tsum_finsetSum (s := Finset.univ)
    (fun k _ => (hterm (u k)).summable)]
  apply (summable_sum (fun k _ => (hterm (u k)).summable)).tsum_le_tsum _ hSum
  intro i
  have hcoeff (k : κ) : ‖⟪u k, b i⟫_ℝ‖ ^ 2 = (b.repr (u k) i) ^ 2 := by
    rw [b.repr_apply_apply, real_inner_comm (b i) (u k)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hB : (∑ k, (b.repr (u k) i) ^ 2) ≤ 1 := by
    simpa only [hcoeff, b.orthonormal.norm_eq_one, one_pow] using
      hu.sum_inner_products_le (s := Finset.univ) (b i)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hB (hq i)).trans_eq (mul_one _)

def truncatedGreenCoefficient (t e : ℝ) : ℝ :=
  e * (1 - exp (-(t * e⁻¹)))

theorem truncatedGreenCoefficient_nonneg {t e : ℝ} (ht : 0 ≤ t) (he : 0 < e) :
    0 ≤ truncatedGreenCoefficient t e := by
  apply mul_nonneg he.le
  apply sub_nonneg.mpr
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (inv_pos.mpr he).le))

def spectralGreenRemainder (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) {t : ℝ} (ht : 0 < t) : H →L[ℝ] H :=
  G - G.comp ((powerHeat b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr (hp i)).le) 1 ht).comp G)

theorem spectralGreenRemainder_repr (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (x : H) (i : ι) :
    b.repr (spectralGreenRemainder b e hp G ht x) i =
      truncatedGreenCoefficient t (e i) * b.repr x i := by
  change b.repr (G x - G (powerHeat b (fun k => (e k)⁻¹)
    (fun k => (inv_pos.mpr (hp k)).le) 1 ht (G x))) i = _
  rw [map_sub]
  change b.repr (G x) i - b.repr (G (powerHeat b (fun k => (e k)⁻¹)
    (fun k => (inv_pos.mpr (hp k)).le) 1 ht (G x))) i = _
  rw [green_basis_coeff b e G hG he, green_basis_coeff b e G hG he,
    powerHeat_repr, green_basis_coeff b e G hG he, pow_one]
  unfold truncatedGreenCoefficient
  field_simp [(hp i).ne']

end FiniteTrace

/-- In each positive integer angular mode, the actual spectral
truncation has a harmonic lower bound with a uniform square-order
error. The comparison is to its nonnegative spectral trace, not to a
chosen diagonal representative of an almost-everywhere kernel. -/
theorem annulus_spectral_trace_lower {ι : Type*} (n : ℕ)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ) (hp : ∀ i, 0 < e i)
    (he : ∀ i, annulusGreenOperator n (b i) = e i • b i)
    {t : ℝ} (ht : 0 < t) (hSum : Summable (fun i => truncatedGreenCoefficient t (e i))) :
    annulusTraceConstant / ((n + 1 : ℕ) : ℝ) -
        (t⁻¹ / 4) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      ∑' i, truncatedGreenCoefficient t (e i) := by
  let T := powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 1 ht
  have hT : ‖T‖ ≤ t⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound T (inv_nonneg.mpr ht.le)
    intro x
    simpa only [Nat.factorial_one, Nat.cast_one, pow_one, one_div] using
      powerHeat_bound b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 1 ht x
  have hhigh := nonnegativeDiagonal_finite_trace_le b
    (spectralGreenRemainder b e hp (annulusGreenOperator n) ht)
    (fun i => truncatedGreenCoefficient t (e i))
    (fun i => truncatedGreenCoefficient_nonneg ht.le (hp i))
    (spectralGreenRemainder_repr b e hp (annulusGreenOperator n)
      (greenOperator_symmetric (annulusChargedParameter_pos n)) he ht)
    hSum (annulusCellVector n) (annulusCellVector_orthonormal n)
  change (∑ i : Fin (n + 1), ⟪annulusCellVector n i,
    annulusGreenOperator n (annulusCellVector n i) -
      annulusGreenOperator n (T (annulusGreenOperator n (annulusCellVector n i)))⟫_ℝ) ≤ _ at hhigh
  have hlow := annulus_truncated_trace_lower n T
  have herror : ‖T‖ * ((2 * ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 ≤
      (t⁻¹ / 4) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    calc
      _ ≤ t⁻¹ * ((2 * ((n + 1 : ℕ) : ℝ))⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right hT (sq_nonneg _)
      _ = _ := by
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [ht.ne', hn]
        ring
  linarith

/-- The positive integer angular subsectors already force infinite
finite-duration spectral trace. The basis and eigenrelation refer to
the actual charged Green operator for every mode. No spectrum-counting
formula and no diagonal Green-kernel identity is assumed. -/
theorem annulus_spectral_trace_angular_diverges (ι : ℕ → Type*)
    (b : ∀ n, HilbertBasis (ι n) ℝ RealRadialL2) (e : ∀ n, ι n → ℝ)
    (hp : ∀ n i, 0 < e n i)
    (he : ∀ n i, annulusGreenOperator n (b n i) = e n i • b n i)
    {t : ℝ} (ht : 0 < t) :
    (∑' n, ∑' i, ENNReal.ofReal (truncatedGreenCoefficient t (e n i))) = ⊤ := by
  by_contra hfinite
  have hq (n : ℕ) (i : ι n) : 0 ≤ truncatedGreenCoefficient t (e n i) :=
    truncatedGreenCoefficient_nonneg ht.le (hp n i)
  have hmode (n : ℕ) :
      (∑' i, ENNReal.ofReal (truncatedGreenCoefficient t (e n i))) ≠ ⊤ :=
    ENNReal.ne_top_of_tsum_ne_top hfinite n
  have hSum (n : ℕ) : Summable (fun i => truncatedGreenCoefficient t (e n i)) :=
    (ENNReal.summable_toReal (hmode n)).congr fun i => ENNReal.toReal_ofReal (hq n i)
  let f : ℕ → ℝ := fun n => ∑' i, truncatedGreenCoefficient t (e n i)
  have hf (n : ℕ) : 0 ≤ f n := tsum_nonneg (hq n)
  have hmatch (n : ℕ) :
      (∑' i, ENNReal.ofReal (truncatedGreenCoefficient t (e n i))).toReal = f n := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (hq n) (hSum n)]
    exact ENNReal.toReal_ofReal (hf n)
  have hs : Summable f := (ENNReal.summable_toReal hfinite).congr hmatch
  exact not_summable_of_harmonic_minus_square f annulusTraceConstant (t⁻¹ / 4)
    annulusTraceConstant_pos
    (fun n => annulus_spectral_trace_lower n (b n) (e n) (hp n) (he n) ht (hSum n)) hs

end ActualSpectralTrace

section ActualOneInterval

open Real Set MeasureTheory UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ENNReal BigOperators

/-- A one-coordinate product integral is the scalar integral, for an
arbitrary nonnegative integrand. This measure equivalence is valid on
the diagonal and does not use an endpoint product-a.e. identity. -/
theorem lintegral_finOne (μ : Measure ℝ) (f : (Fin 1 → ℝ) → ℝ≥0∞) :
    (∫⁻ x : Fin 1 → ℝ, f x ∂Measure.pi (fun _ : Fin 1 => μ)) =
      ∫⁻ x : ℝ, f (fun _ => x) ∂μ := by
  have h := ((measurePreserving_funUnique μ (Fin 1)).symm).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) f
  simpa only [MeasurableEquiv.funUnique_symm_apply] using h.symm

theorem radialHeatWordCost_one (S : NormalWordSpectra) (T : ℝ)
    (p : Fin 1 → ℝ) (mode : Fin 1 → ℤ) :
    radialHeatWordCost S T p mode =
      ∫⁻ t in Ioo (0 : ℝ) T, ∫⁻ r,
        ENNReal.ofReal (r ^ (-p 0)) *
          ENNReal.ofReal (modeHeatKernel S (mode 0) t r r) ∂radialMeasure := by
  unfold radialHeatWordCost
  rw [lintegral_finOne]
  apply lintegral_congr
  intro t
  rw [lintegral_finOne]
  apply lintegral_congr
  intro r
  simp [radialHeatWordIntegrand, radialWordWeight]

/-- The actual heat diagonal with an ordinary finite duration. Its
spectral trace identity is proved pointwise by Parseval in the charged
heat construction, independently of any off-diagonal Green identity. -/
def modeHeatTimeTrace (S : NormalWordSpectra) (T : ℝ) (j : ℤ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) T,
    ∫⁻ r, ENNReal.ofReal (modeHeatKernel S j t r r) ∂radialMeasure

theorem modeHeatTimeTrace_le_one_word (S : NormalWordSpectra) (T : ℝ)
    (p : Fin 1 → ℝ) (hp : 0 ≤ p 0) (mode : Fin 1 → ℤ) :
    modeHeatTimeTrace S T (mode 0) ≤ radialHeatWordCost S T p mode := by
  rw [radialHeatWordCost_one]
  apply lintegral_mono
  intro t
  apply lintegral_mono_ae
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem] with r hr
  have hw : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (-p 0)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (neg_nonpos.mpr hp))
  simpa only [one_mul] using
    mul_le_mul_right' hw (ENNReal.ofReal (modeHeatKernel S (mode 0) t r r))

theorem modeHeatTimeTrace_charged (S : NormalWordSpectra) {T : ℝ} (hT : 0 ≤ T)
    (j : ℤ) (hj : j ≠ 0) :
    modeHeatTimeTrace S T j =
      ∑' i, ENNReal.ofReal
        (truncatedGreenCoefficient T ((S.charged ⟨j, hj⟩).eigenvalue i)) := by
  have hkernel (t r s : ℝ) : modeHeatKernel S j t r s =
      (S.chargedData j hj).heatKernel t r s := by
    change (S.modePackage j).2.heatKernel t r s = _
    rw [S.modePackage_nonzero j hj]
  unfold modeHeatTimeTrace
  simp_rw [hkernel]
  simpa only [NormalWordSpectra.chargedData, truncatedGreenCoefficient,
    restrict_Ioo_eq_restrict_Ioc] using
    charged_heatKernel_time_trace (chargedModeParameter_pos j hj)
      (S.charged ⟨j, hj⟩).basis (S.charged ⟨j, hj⟩).eigenvalue
      (S.charged ⟨j, hj⟩).eigenvector hT

theorem chargedModeParameter_annulusMode (n : ℕ) :
    chargedModeParameter (annulusMode n) = annulusChargedParameter n := by
  unfold chargedModeParameter annulusChargedParameter
  rw [annulusMode_abs]

theorem annulusGreenOperator_eq_actual (n : ℕ) :
    annulusGreenOperator n =
      greenOperator (chargedModeParameter_pos (annulusMode n) (annulusMode_ne_zero n)) := by
  unfold annulusGreenOperator
  simp only [chargedModeParameter_annulusMode]

/-- The concrete annulus-cell trace lower bound is now instantiated
with the actual charged eigenbases and the actual pointwise heat
diagonal. The positive integer angular modes alone give divergence. -/
theorem annulus_actual_heat_trace_diverges (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) :
    (∑' n : ℕ, modeHeatTimeTrace S T (annulusMode n)) = ⊤ := by
  let q (n : ℕ) : NonzeroAngularMode := ⟨annulusMode n, annulusMode_ne_zero n⟩
  let ι (n : ℕ) : Type := (S.charged (q n)).index
  let b (n : ℕ) : HilbertBasis (ι n) ℝ RealRadialL2 := (S.charged (q n)).basis
  let e (n : ℕ) : ι n → ℝ := (S.charged (q n)).eigenvalue
  have hp (n : ℕ) (i : ι n) : 0 < e n i :=
    greenOperator_eigenvalue_pos (chargedModeParameter_pos (q n).val (q n).property)
      ((b n).orthonormal.ne_zero i) ((S.charged (q n)).eigenvector i)
  have he (n : ℕ) (i : ι n) : annulusGreenOperator n (b n i) = e n i • b n i := by
    rw [annulusGreenOperator_eq_actual]
    exact (S.charged (q n)).eigenvector i
  calc
    _ = ∑' n : ℕ, ∑' i : ι n,
        ENNReal.ofReal (truncatedGreenCoefficient T (e n i)) := by
      apply tsum_congr
      intro n
      exact modeHeatTimeTrace_charged S hT.le (annulusMode n) (annulusMode_ne_zero n)
    _ = ⊤ := annulus_spectral_trace_angular_diverges ι b e hp he hT

theorem shifted_annulusMode_injective (s : ℤ) :
    Function.Injective (fun n : ℕ => annulusMode n - s) := by
  intro m n h
  have hmode : annulusMode m = annulusMode n := sub_left_injective h
  change ((m + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) at hmode
  have hnat : m + 1 = n + 1 := by exact_mod_cast hmode
  omega

/-- A nonnegative singular radial power cannot remove the actual
one-insertion angular divergence. Shifting the starting momentum only
reindexes the injective positive-mode subsequence. -/
theorem normal_word_one_interval_diverges (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin 1 → ℝ) (hp : 0 ≤ p 0)
    (σ : Fin 1 → ℤ) : totalRadialHeatCost S T p σ = ⊤ := by
  apply top_unique
  rw [← annulus_actual_heat_trace_diverges S hT]
  calc
    _ ≤ ∑' n : ℕ, radialHeatWordCost S T p (fun _ : Fin 1 => annulusMode n) :=
      ENNReal.tsum_le_tsum fun n =>
        modeHeatTimeTrace_le_one_word S T p hp (fun _ : Fin 1 => annulusMode n)
    _ = ∑' n : ℕ, radialHeatWordCost S T p
        (fun i : Fin 1 => annulusMode n - σ 0 + σ i) := by
      apply tsum_congr
      intro n
      congr 1
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi, sub_add_cancel]
    _ ≤ totalRadialHeatCost S T p σ :=
      ENNReal.tsum_comp_le_tsum_of_injective (shifted_annulusMode_injective (σ 0))
        (fun m : ℤ => radialHeatWordCost S T p (fun i => m + σ i))

/-- The complete finite-duration criterion for every nonempty scalar
word with the source's nonnegative singular powers. It includes the
one-insertion exclusion, the all-charged power condition, and every
strict neutral-subset condition in the finite exceptional sectors.
The conclusion holds for every positive ordinary duration. -/
theorem normal_word_all_lengths_iff {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ p i)
    (σ : Fin (n + 1) → ℤ) :
    totalRadialHeatCost S T p σ ≠ ⊤ ↔
      1 < n + 1 ∧ ((∑ i, p i) < 8 * ((n + 1 : ℕ) : ℝ) - 3) ∧
        ∀ m ∈ exceptionalAngularModes σ,
          cyclicNeutralSubsetCondition p (fun i => m + σ i) := by
  cases n with
  | zero =>
      rw [normal_word_one_interval_diverges S hT p (hp 0) σ]
      simp
  | succ n =>
      have hn : 1 < n + 2 := by omega
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, hn, true_and] using
        normal_word_finite_duration_iff S hT p σ

/-- The same source criterion for the canonically chosen actual
charged/neutral heat family; no eigenbasis or comparison hypothesis is
supplied by the caller. -/
theorem canonical_normal_word_all_lengths_iff {n : ℕ}
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ p i)
    (σ : Fin (n + 1) → ℤ) :
    totalRadialHeatCost canonicalNormalWordSpectra T p σ ≠ ⊤ ↔
      1 < n + 1 ∧ ((∑ i, p i) < 8 * ((n + 1 : ℕ) : ℝ) - 3) ∧
        ∀ m ∈ exceptionalAngularModes σ,
          cyclicNeutralSubsetCondition p (fun i => m + σ i) :=
  normal_word_all_lengths_iff canonicalNormalWordSpectra hT p hp σ

end ActualOneInterval

section ClosedAngularRouting

open scoped BigOperators ENNReal

/-- Cumulative angular shifts before the indicated junction. -/
def angularPrefixOffsets {n : ℕ} (ℓ : Fin (n + 1) → ℤ)
    (i : Fin (n + 1)) : ℤ := Fin.partialSum ℓ i.castSucc

theorem angularPrefixOffsets_cycle {n : ℕ} (ℓ : Fin (n + 1) → ℤ)
    (hclosed : ∑ i, ℓ i = 0) (i : Fin (n + 1)) :
    angularPrefixOffsets ℓ (i + 1) - angularPrefixOffsets ℓ i = ℓ i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have htotal : Fin.partialSum ℓ (Fin.last (n + 1)) = 0 := by
      change ((List.ofFn ℓ).take (n + 1)).sum = 0
      rw [List.take_of_length_le (by simp : (List.ofFn ℓ).length ≤ n + 1), List.sum_ofFn]
      exact hclosed
    have hlast := Fin.partialSum_succ ℓ (Fin.last n)
    rw [Fin.succ_last, htotal] at hlast
    simp only [angularPrefixOffsets, Fin.last_add_one, Fin.castSucc_zero,
      Fin.partialSum_zero]
    omega
  · simp only [angularPrefixOffsets, Fin.coeSucc_eq_succ, Fin.castSucc_succ,
      Fin.partialSum_succ, add_sub_cancel_left]

/-- The cumulative shift on the outgoing interval, after the current
junction. The cyclic definition retains the ordinary start/end closure. -/
def closedAngularOffsets {n : ℕ} (ℓ : Fin (n + 1) → ℤ)
    (i : Fin (n + 1)) : ℤ := angularPrefixOffsets ℓ (i + 1)

theorem closedAngularOffsets_eq_partialSum {n : ℕ} (ℓ : Fin (n + 1) → ℤ)
    (hclosed : ∑ i, ℓ i = 0) (i : Fin (n + 1)) :
    closedAngularOffsets ℓ i = Fin.partialSum ℓ i.succ := by
  have h := angularPrefixOffsets_cycle ℓ hclosed i
  rw [Fin.partialSum_succ]
  change angularPrefixOffsets ℓ (i + 1) = angularPrefixOffsets ℓ i + ℓ i
  omega

theorem closedAngularOffsets_cycle {n : ℕ} (ℓ : Fin (n + 1) → ℤ)
    (hclosed : ∑ i, ℓ i = 0) (i : Fin (n + 1)) :
    closedAngularOffsets ℓ (i + 1) - closedAngularOffsets ℓ i = ℓ (i + 1) :=
  angularPrefixOffsets_cycle ℓ hclosed (i + 1)

/-- Exact source routing for a closed list of scalar Fourier shifts,
together with the complete criterion for its actual positive radial
heat trace and independent ordinary durations. -/
theorem closed_scalar_word_criterion {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ℓ : Fin (n + 1) → ℤ) (hclosed : ∑ i, ℓ i = 0) :
    (∀ i, closedAngularOffsets ℓ (i + 1) - closedAngularOffsets ℓ i = ℓ (i + 1)) ∧
    (totalRadialHeatCost S T p (closedAngularOffsets ℓ) ≠ ⊤ ↔
      1 < n + 1 ∧ ((∑ i, p i) < 8 * ((n + 1 : ℕ) : ℝ) - 3) ∧
        ∀ m ∈ exceptionalAngularModes (closedAngularOffsets ℓ),
          cyclicNeutralSubsetCondition p (fun i => m + closedAngularOffsets ℓ i)) :=
  ⟨closedAngularOffsets_cycle ℓ hclosed,
    normal_word_all_lengths_iff S hT p hp (closedAngularOffsets ℓ)⟩

/-- The complete source criterion with canonical actual Friedrichs
heat kernels and the source's duration-outer angular trace order. -/
theorem canonical_closed_scalar_word_criterion {n : ℕ}
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ℓ : Fin (n + 1) → ℤ) (hclosed : ∑ i, ℓ i = 0) :
    (∀ i, closedAngularOffsets ℓ (i + 1) - closedAngularOffsets ℓ i = ℓ (i + 1)) ∧
    (totalRadialDurationFirstCost canonicalNormalWordSpectra T p (closedAngularOffsets ℓ) ≠ ⊤ ↔
      1 < n + 1 ∧ ((∑ i, p i) < 8 * ((n + 1 : ℕ) : ℝ) - 3) ∧
        ∀ m ∈ exceptionalAngularModes (closedAngularOffsets ℓ),
          cyclicNeutralSubsetCondition p (fun i => m + closedAngularOffsets ℓ i)) := by
  refine ⟨closedAngularOffsets_cycle ℓ hclosed, ?_⟩
  rw [← totalRadialHeatCost_eq_durationFirst canonicalNormalWordSpectra T p
    (closedAngularOffsets ℓ)]
  exact canonical_normal_word_all_lengths_iff hT p hp (closedAngularOffsets ℓ)

end ClosedAngularRouting

end UV.ExpandedNormalWord

-- BEGIN ONE-INTERVAL AXIOM GATE
run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the one-interval normal-word audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedPositiveHeatGreen.neutralDepthInitial_formula,
    `UV.ExpandedPositiveHeatGreen.neutralDepthInitial_deep_lower,
    `UV.ExpandedNormalWord.subsetCost_empty,
    `UV.ExpandedNormalWord.exponent_zero,
    `UV.ExpandedNormalWord.dyadicWeight_pos,
    `UV.ExpandedNormalWord.nat_cast_drop_add,
    `UV.ExpandedNormalWord.min_cast_drop_add,
    `UV.ExpandedNormalWord.exponent_drop,
    `UV.ExpandedNormalWord.levelSet_drop,
    `UV.ExpandedNormalWord.mass_drop,
    `UV.ExpandedNormalWord.exponent_eq_sum_level_cost,
    `UV.ExpandedNormalWord.exists_uniform_negative_margin,
    `UV.ExpandedNormalWord.subsetCost_eq_sum_add_internal_edge_count,
    `UV.ExpandedNormalWord.exponent_le_negative_mass,
    `UV.ExpandedNormalWord.geometric_product_eq,
    `UV.ExpandedNormalWord.dyadicWeight_le_geometric_product,
    `UV.ExpandedNormalWord.summable_geometric_product,
    `UV.ExpandedNormalWord.summable_dyadicWeight_of_subset_cost_negative,
    `UV.ExpandedNormalWord.subsetRay_injective,
    `UV.ExpandedNormalWord.exponent_subsetRay,
    `UV.ExpandedNormalWord.dyadicWeight_subsetRay,
    `UV.ExpandedNormalWord.subset_cost_negative_of_summable_dyadicWeight,
    `UV.ExpandedNormalWord.summable_dyadicWeight_iff,
    `UV.ExpandedNormalWord.summable_dyadicWeight_iff_internal_edge_count,
    `UV.ExpandedNormalWord.not_summable_dyadicWeight_of_nonnegative_subset,
    `UV.ExpandedNormalWord.two_opposite_shifts_dyadic_iff,
    `UV.ExpandedNormalWord.four_alternating_shifts_dyadic_iff,
    `UV.ExpandedNormalWord.collarModeGreen_charged_factorization,
    `UV.ExpandedNormalWord.collarModeGreen_charged_exponential_upper,
    `UV.ExpandedNormalWord.chargedGreenDeepConstant_pos,
    `UV.ExpandedNormalWord.collarModeGreen_charged_deep_lower,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_dyadicBox,
    `UV.ExpandedNormalWord.boxIntegral_nonneg,
    `UV.ExpandedNormalWord.integral_norm_blockKernel_dyadicBox,
    `UV.ExpandedNormalWord.boxIntegral_dyadic_bounds,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_iff_summable_dyadicWeight,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_iff_internal_edge_count,
    `UV.ExpandedNormalWord.not_integrableOn_blockKernel_of_nonnegative_subset,
    `UV.ExpandedNormalWord.two_opposite_shifts_block_integral_iff,
    `UV.ExpandedNormalWord.four_alternating_shifts_block_integral_iff,
    `UV.ExpandedNormalWord.lowerBoxConstant_pos,
    `UV.ExpandedNormalWord.upperBoxConstant_pos,
    `UV.ExpandedNormalWord.baseKernel_pos,
    `UV.ExpandedNormalWord.min_scaled_upper,
    `UV.ExpandedNormalWord.blockKernel_dyadicBox_bounds,
    `UV.ExpandedNormalWord.boxVolume_mul_baseKernel,
    `UV.ExpandedNormalWord.mem_blockDomain,
    `UV.ExpandedNormalWord.mem_dyadicBox,
    `UV.ExpandedNormalWord.measurableSet_dyadicBox,
    `UV.ExpandedNormalWord.dyadicBox_subset_domain,
    `UV.ExpandedNormalWord.dyadicBox_coordinate_pos,
    `UV.ExpandedNormalWord.dyadicBoxes_cover,
    `UV.ExpandedNormalWord.dyadicBoxes_disjoint,
    `UV.ExpandedNormalWord.dyadic_width,
    `UV.ExpandedNormalWord.dyadicBox_volume_ne_top,
    `UV.ExpandedNormalWord.dyadicBox_volume_toReal,
    `UV.ExpandedNormalWord.boxVolume_pos,
    `UV.ExpandedNormalWord.rpow_dyadic_comparison,
    `UV.ExpandedNormalWord.dyadic_min,
    `UV.ExpandedNormalWord.blockKernel_pos_on_domain,
    `UV.ExpandedNormalWord.continuousOn_blockKernel_dyadicBox,
    `UV.ExpandedNormalWord.neutralUpperConstant_pos,
    `UV.ExpandedNormalWord.neutralLowerConstant_pos,
    `UV.ExpandedNormalWord.rpow_uniform_comparison,
    `UV.ExpandedNormalWord.measurable_neutralDepthKernel,
    `UV.ExpandedNormalWord.measurable_shiftedBlockKernel,
    `UV.ExpandedNormalWord.neutralDepthKernel_nonneg,
    `UV.ExpandedNormalWord.shiftedBlockKernel_nonneg,
    `UV.ExpandedNormalWord.neutralDepthKernel_upper,
    `UV.ExpandedNormalWord.neutralDepthKernel_shift_lower,
    `UV.ExpandedNormalWord.integrableOn_neutralDepthKernel_iff_shifted,
    `UV.ExpandedNormalWord.integrableOn_neutralDepthKernel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.restrict_positiveBlockDomain,
    `UV.ExpandedNormalWord.neutralDepthKernel_lintegral_ne_top_iff,
    `UV.ExpandedNormalWord.radial_change_arbitrary_power,
    `UV.ExpandedNormalWord.modeRadialGreen_exact,
    `UV.ExpandedNormalWord.modeRadialGreen_nonneg,
    `UV.ExpandedNormalWord.radialGreenWord_factorization,
    `UV.ExpandedNormalWord.depthGreenWord_nonneg,
    `UV.ExpandedNormalWord.measurable_collarDepth,
    `UV.ExpandedNormalWord.measurable_depthVertexWeight,
    `UV.ExpandedNormalWord.measurable_collarModeGreen,
    `UV.ExpandedNormalWord.measurable_collarModeGreen_coordinates,
    `UV.ExpandedNormalWord.radialPowerMeasure_map,
    `UV.ExpandedNormalWord.pi_withDensity_real,
    `UV.ExpandedNormalWord.product_radial_change,
    `UV.ExpandedNormalWord.measurable_depthGreenWord,
    `UV.ExpandedNormalWord.radialPowerMeasure_pi,
    `UV.ExpandedNormalWord.depthPowerMeasure_pi,
    `UV.ExpandedNormalWord.product_radial_change_unweighted,
    `UV.ExpandedNormalWord.radialGreenWord_lintegral_eq_depthGreenWord,
    `UV.ExpandedNormalWord.blockDomain_preimage_add_one,
    `UV.ExpandedNormalWord.integrableOn_shiftedBlockKernel_iff,
    `UV.ExpandedNormalWord.integrableOn_shiftedBlockKernel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.shifted_block_integral_iff_internal_edge_count,
    `UV.ExpandedNormalWord.neutralLeft_hasDerivAt,
    `UV.ExpandedNormalWord.neutralLeft_laplacian,
    `UV.ExpandedNormalWord.neutralRight_hasDerivAt,
    `UV.ExpandedNormalWord.neutralRight_laplacian,
    `UV.ExpandedNormalWord.neutral_wronskian,
    `UV.ExpandedNormalWord.neutralCollarGreen_fundamental_formula,
    `UV.ExpandedNormalWord.neutralCollarGreen_dirichlet_values,
    `UV.ExpandedNormalWord.neutralGreenApplied_boundary_values,
    `UV.ExpandedNormalWord.neutralGreen_solves,
    `UV.ExpandedNormalWord.neutralGreenApplied_eq_integral,
    `UV.ExpandedNormalWord.depthGreenWord_all_neutral,
    `UV.ExpandedNormalWord.radialGreenWord_all_neutral_finite_iff,
    `UV.ExpandedNormalWord.mem_unitBox,
    `UV.ExpandedNormalWord.measurableSet_unitBox,
    `UV.ExpandedNormalWord.unitBox_subset_domain,
    `UV.ExpandedNormalWord.unitBoxes_cover,
    `UV.ExpandedNormalWord.unitBoxes_disjoint,
    `UV.ExpandedNormalWord.unitBox_volume,
    `UV.ExpandedNormalWord.unitBox_volume_ne_top,
    `UV.ExpandedNormalWord.integrableOn_iff_summable_of_unitBox_bounds,
    `UV.ExpandedNormalWord.mixedLowerConstant_pos,
    `UV.ExpandedNormalWord.mixedUpperConstant_pos,
    `UV.ExpandedNormalWord.chargeVariation_nonneg,
    `UV.ExpandedNormalWord.measurable_mixedModel,
    `UV.ExpandedNormalWord.mixedModel_pos,
    `UV.ExpandedNormalWord.mixedLatticeWeight_pos,
    `UV.ExpandedNormalWord.unitBox_edge_variation,
    `UV.ExpandedNormalWord.unitBox_chargeVariation,
    `UV.ExpandedNormalWord.mixedModel_unitBox_bounds,
    `UV.ExpandedNormalWord.integrableOn_mixedModel_iff_summable,
    `UV.ExpandedNormalWord.summable_unitBlockWeight_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.summable_shifted_rpow_mul_exp,
    `UV.ExpandedNormalWord.offsetDecay_pos,
    `UV.ExpandedNormalWord.summable_offsetDecay,
    `UV.ExpandedNormalWord.summable_finite_integer_product,
    `UV.ExpandedNormalWord.summable_offsetDecay_product,
    `UV.ExpandedNormalWord.chargedAdjacent_symmetric,
    `UV.ExpandedNormalWord.chargeVariation_edge_le,
    `UV.ExpandedNormalWord.chargedAdjacent_difference_le,
    `UV.ExpandedNormalWord.chargedPath_difference_bound,
    `UV.ExpandedNormalWord.chargedComponents_offset_bound,
    `UV.ExpandedNormalWord.rpow_product_grouped,
    `UV.ExpandedNormalWord.latticeLift_injective,
    `UV.ExpandedNormalWord.latticeEncoding_injective,
    `UV.ExpandedNormalWord.latticeOffsets_cast,
    `UV.ExpandedNormalWord.mixedLatticeWeight_lift,
    `UV.ExpandedNormalWord.summable_contracted_of_summable_mixed,
    `UV.ExpandedNormalWord.shifted_coordinate_offset_bound,
    `UV.ExpandedNormalWord.shifted_rpow_offset_bound,
    `UV.ExpandedNormalWord.one_le_offsetProduct,
    `UV.ExpandedNormalWord.coordinate_le_offsetProduct,
    `UV.ExpandedNormalWord.vertexProduct_offset_bound,
    `UV.ExpandedNormalWord.neutralProduct_offset_bound,
    `UV.ExpandedNormalWord.offsetDecay_product_factorization,
    `UV.ExpandedNormalWord.mixedLatticeWeight_le_contracted_offsets,
    `UV.ExpandedNormalWord.summable_mixed_iff_contracted,
    `UV.ExpandedNormalWord.summable_mixed_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.integrableOn_mixedModel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.chargedComponent_representative,
    `UV.ExpandedNormalWord.chargedComponent_same_edge,
    `UV.ExpandedNormalWord.chargedComponent_connected,
    `UV.ExpandedNormalWord.integrableOn_mixedModel_iff_charged_components,
    `UV.ExpandedNormalWord.chargedGreenAmplitude_pos,
    `UV.ExpandedNormalWord.chargedGreen_unit_exponential_upper,
    `UV.ExpandedNormalWord.chargedGreen_exponential_lower,
    `UV.ExpandedNormalWord.chargedFrequencyBound_pos,
    `UV.ExpandedNormalWord.chargedFrequency_le_bound,
    `UV.ExpandedNormalWord.mixedGreenUpperConstant_pos,
    `UV.ExpandedNormalWord.mixedGreenLowerConstant_pos,
    `UV.ExpandedNormalWord.measurable_mixedGreenKernel,
    `UV.ExpandedNormalWord.mixedGreenKernel_nonneg,
    `UV.ExpandedNormalWord.chargedExponential_product,
    `UV.ExpandedNormalWord.mixedGreenKernel_upper,
    `UV.ExpandedNormalWord.mixedGreenKernel_shift_lower,
    `UV.ExpandedNormalWord.integrableOn_mixedGreenKernel_iff_charged_components,
    `UV.ExpandedNormalWord.mixedGreenKernel_lintegral_ne_top_iff,
    `UV.ExpandedNormalWord.cyclicBlockExponent_eq,
    `UV.ExpandedNormalWord.depthGreenWord_eq_mixedGreenKernel,
    `UV.ExpandedNormalWord.radialGreenWord_finite_iff_charged_components,
    `UV.ExpandedNormalWord.deepLatticeLift_injective,
    `UV.ExpandedNormalWord.deep_unitBox_coordinates,
    `UV.ExpandedNormalWord.deep_unitBox_depth,
    `UV.ExpandedNormalWord.deep_unitBox_charged_difference,
    `UV.ExpandedNormalWord.summable_of_integrableOn_unitBox_lower,
    `UV.ExpandedNormalWord.deepBoxWordConstant_pos,
    `UV.ExpandedNormalWord.deep_unitBox_vertex_bound,
    `UV.ExpandedNormalWord.finiteDurationDepthKernel_deepBox_lower,
    `UV.ExpandedNormalWord.finiteDurationDepthKernel_subset_cost_negative,
    `UV.ExpandedNormalWord.finiteDurationDepthKernel_integrable_iff,
    `UV.ExpandedNormalWord.charged_depth_weighted_uniform_bound,
    `UV.ExpandedNormalWord.chargedUniformRowFactor_tendsto_zero,
    `UV.ExpandedNormalWord.collarRadius_square,
    `UV.ExpandedNormalWord.modeRadialGreen_uniform_depth_bound,
    `UV.ExpandedNormalWord.modeRadialGreen_uniform_small_deep,
    `UV.ExpandedNormalWord.collarDepth_antitone_of_pos,
    `UV.ExpandedNormalWord.modeRadialGreen_uniform_small_near_tip,
    `UV.ExpandedNormalWord.angularWeight_le_one,
    `UV.ExpandedNormalWord.summable_angularWeight_square_shift,
    `UV.ExpandedNormalWord.summable_angularWeight_two_shifts,
    `UV.ExpandedNormalWord.summable_angularWeight_shift_product,
    `UV.ExpandedNormalWord.chargedModeParameter_pos,
    `UV.ExpandedNormalWord.chargedModeGreenRow_norm_le,
    `UV.ExpandedNormalWord.chargedModeGreenRow_uniform_small_deep,
    `UV.ExpandedNormalWord.chargedModeGreenRow_uniform_small_near_tip,
    `UV.ExpandedNormalWord.chargedModeGreenRow_sandwich_small_deep,
    `UV.ExpandedNormalWord.chargedDepthRemainder_radial_identity,
    `UV.ExpandedNormalWord.chargedDepthRemainder_deep_lower,
    `UV.ExpandedNormalWord.quasiMeasurePreserving_fin_pair,
    `UV.ExpandedNormalWord.cyclic_successor_ne,
    `UV.ExpandedNormalWord.ae_cyclic_duration_product,
    `UV.ExpandedNormalWord.cyclic_duration_lintegral_eq,
    `UV.ExpandedNormalWord.cyclic_routing_duration_lintegral_eq,
    `UV.ExpandedNormalWord.radialHeatData_cycle_full,
    `UV.ExpandedNormalWord.radialHeatData_cycle_initial,
    `UV.ExpandedNormalWord.radialHeatData_routing_full,
    `UV.ExpandedNormalWord.radialHeatData_routing_initial,
    `UV.ExpandedNormalWord.chargedRadialHeatData_tail_rows,
    `UV.ExpandedNormalWord.chargedDataDepthInitial_eq_remainder,
    `UV.ExpandedNormalWord.chargedDataDepthInitial_deep_lower,
    `UV.ExpandedNormalWord.fullCycle_connected,
    `UV.ExpandedNormalWord.allChargedCycle_connected,
    `UV.ExpandedNormalWord.allChargedBlock_subsingleton,
    `UV.ExpandedNormalWord.allChargedBlock_exponent,
    `UV.ExpandedNormalWord.radialGreenWord_allCharged_finite_iff,
    `UV.ExpandedNormalWord.fullCycleModel_integrable_iff,
    `UV.ExpandedNormalWord.allChargedVertexConstant_pos,
    `UV.ExpandedNormalWord.depthGreenWord_allCharged_upper,
    `UV.ExpandedNormalWord.radialGreenWord_allCharged_uniform_majorant,
    `UV.ExpandedNormalWord.allChargedRadialSum_finite,
    `UV.ExpandedNormalWord.mem_exceptionalAngularModes,
    `UV.ExpandedNormalWord.exists_allChargedSector,
    `UV.ExpandedNormalWord.radialSectorMass_finite_iff,
    `UV.ExpandedNormalWord.totalRadialGreen_finite_iff,
    `UV.ExpandedNormalWord.normalWordSpectra_nonempty,
    `UV.ExpandedNormalWord.data_kernel_eq_modeRadialGreen_closed,
    `UV.ExpandedNormalWord.data_kernel_eq_modeRadialGreen,
    `UV.ExpandedNormalWord.modeHeatKernel_measurable,
    `UV.ExpandedNormalWord.modeInitialKernel_measurable,
    `UV.ExpandedNormalWord.measurable_collarRadius,
    `UV.ExpandedNormalWord.modeDepthInitial_measurable,
    `UV.ExpandedNormalWord.collarRadius_mem_Ioc,
    `UV.ExpandedNormalWord.modeInitialKernel_bounds,
    `UV.ExpandedNormalWord.modeDepthInitial_bounds,
    `UV.ExpandedNormalWord.modeDepthInitial_neutral,
    `UV.ExpandedNormalWord.modeDepthInitial_charged,
    `UV.ExpandedNormalWord.modeDepthInitial_charged_deep_lower,
    `UV.ExpandedNormalWord.modeDepthInitial_neutral_deep_lower,
    `UV.ExpandedNormalWord.measurable_depthInitialWord,
    `UV.ExpandedNormalWord.depthInitialWord_nonneg,
    `UV.ExpandedNormalWord.depthInitialWord_upper,
    `UV.ExpandedNormalWord.depthInitialWord_eq_finiteDuration,
    `UV.ExpandedNormalWord.depthInitialWord_integrable_iff,
    `UV.ExpandedNormalWord.depthInitialWord_finite_iff,
    `UV.ExpandedNormalWord.modeInitialKernel_radial_factorization,
    `UV.ExpandedNormalWord.radialInitialWord_factorization,
    `UV.ExpandedNormalWord.radialInitialWord_lintegral_eq_depthInitialWord,
    `UV.ExpandedNormalWord.radialInitialWord_finite_iff,
    `UV.ExpandedNormalWord.radialInitialWord_upper,
    `UV.ExpandedNormalWord.radialMeasure_pi,
    `UV.ExpandedNormalWord.measurable_radialWordWeight,
    `UV.ExpandedNormalWord.radialHeatWordIntegrand_measurable,
    `UV.ExpandedNormalWord.radialHeatWordCost_eq_initial,
    `UV.ExpandedNormalWord.radialHeatWordCost_finite_iff,
    `UV.ExpandedNormalWord.radialHeatWordCost_le_green,
    `UV.ExpandedNormalWord.normal_word_finite_duration_iff,
    `UV.ExpandedNormalWord.annulusCellWidth_pos,
    `UV.ExpandedNormalWord.annulusCellWidth_total,
    `UV.ExpandedNormalWord.annulusCell_bounds,
    `UV.ExpandedNormalWord.annulusCell_subset_Ioo,
    `UV.ExpandedNormalWord.annulusCell_subset_Ioc,
    `UV.ExpandedNormalWord.measurableSet_annulusCell,
    `UV.ExpandedNormalWord.annulusCells_disjoint,
    `UV.ExpandedNormalWord.annulusCell_measure,
    `UV.ExpandedNormalWord.annulusCell_measureReal,
    `UV.ExpandedNormalWord.annulusCell_measure_ne_top,
    `UV.ExpandedNormalWord.collarDepth_hasDerivAt,
    `UV.ExpandedNormalWord.collarDepth_annulus_lipschitz,
    `UV.ExpandedNormalWord.annulusCell_depth_lower,
    `UV.ExpandedNormalWord.annulusCell_depth_difference,
    `UV.ExpandedNormalWord.annulusMode_ne_zero,
    `UV.ExpandedNormalWord.annulusMode_abs,
    `UV.ExpandedNormalWord.annulusGreenConstant_pos,
    `UV.ExpandedNormalWord.annulusCell_Green_lower,
    `UV.ExpandedNormalWord.annulusCellAmplitude_pos,
    `UV.ExpandedNormalWord.annulusCellAmplitude_normalization,
    `UV.ExpandedNormalWord.annulusCellVector_coe,
    `UV.ExpandedNormalWord.annulusCellVector_orthonormal,
    `UV.ExpandedNormalWord.annulusChargedParameter_pos,
    `UV.ExpandedNormalWord.annulusKernel_measurable,
    `UV.ExpandedNormalWord.annulusKernel_bound,
    `UV.ExpandedNormalWord.annulusGreenOperator_coe,
    `UV.ExpandedNormalWord.annulusCell_Kernel_lower,
    `UV.ExpandedNormalWord.annulusCellVector_pair_eq,
    `UV.ExpandedNormalWord.annulusCellVector_pair_lower,
    `UV.ExpandedNormalWord.annulusTraceConstant_pos,
    `UV.ExpandedNormalWord.annulus_Green_trace_lower,
    `UV.ExpandedNormalWord.realRadialL2_norm_sq_integral,
    `UV.ExpandedNormalWord.annulusGreenRow_norm_sq_le,
    `UV.ExpandedNormalWord.annulusGreenOperator_finite_square_sum,
    `UV.ExpandedNormalWord.annulus_truncated_trace_lower,
    `UV.ExpandedNormalWord.not_summable_of_harmonic_minus_square,
    `UV.ExpandedNormalWord.tsum_ofReal_eq_top_of_harmonic_minus_square,
    `UV.ExpandedNormalWord.nonnegativeDiagonal_finite_trace_le,
    `UV.ExpandedNormalWord.truncatedGreenCoefficient_nonneg,
    `UV.ExpandedNormalWord.spectralGreenRemainder_repr,
    `UV.ExpandedNormalWord.annulus_spectral_trace_lower,
    `UV.ExpandedNormalWord.annulus_spectral_trace_angular_diverges,
    `UV.ExpandedNormalWord.lintegral_finOne,
    `UV.ExpandedNormalWord.radialHeatWordCost_one,
    `UV.ExpandedNormalWord.modeHeatTimeTrace_le_one_word,
    `UV.ExpandedNormalWord.modeHeatTimeTrace_charged,
    `UV.ExpandedNormalWord.chargedModeParameter_annulusMode,
    `UV.ExpandedNormalWord.annulusGreenOperator_eq_actual,
    `UV.ExpandedNormalWord.annulus_actual_heat_trace_diverges,
    `UV.ExpandedNormalWord.shifted_annulusMode_injective,
    `UV.ExpandedNormalWord.normal_word_one_interval_diverges,
    `UV.ExpandedNormalWord.normal_word_all_lengths_iff,
    `UV.ExpandedNormalWord.canonical_normal_word_all_lengths_iff,
    `UV.ExpandedNormalWord.angularPrefixOffsets_cycle,
    `UV.ExpandedNormalWord.closedAngularOffsets_eq_partialSum,
    `UV.ExpandedNormalWord.closedAngularOffsets_cycle,
    `UV.ExpandedNormalWord.closed_scalar_word_criterion,
    `UV.ExpandedNormalWord.canonical_closed_scalar_word_criterion,
    `UV.ExpandedNormalWord.totalRadialHeatCost_eq_durationFirst]
  for name in roots do
    unless env.contains name do
      throwError "Missing one-interval normal-word theorem {name}"
  Lean.logInfo m!"One-interval normal-word support presence: {roots.size} theorems"
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ExpandedNormalWord).isPrefixOf name ||
        name.toString.startsWith "_private.UV.ExpandedNormalWord" then
      some name else none
  let extra : Array Lean.Name := #[
    `UV.ExpandedPositiveHeatGreen.neutralDepthInitial,
    `UV.ExpandedPositiveHeatGreen.neutralDepthInitial_formula,
    `UV.ExpandedPositiveHeatGreen.neutralDepthInitial_deep_lower]
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
    for name in extra do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless allowed.contains dependency do
      throwError "Unapproved axiom {dependency} in one-interval normal-word assembly"
  Lean.logInfo m!"One-interval normal-word namespace audited: {names.length} declarations"
  Lean.logInfo m!"One-interval normal-word transitive axioms: {state.axioms.toList}"
-- END ONE-INTERVAL AXIOM GATE
