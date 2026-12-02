import UV.CliffordLateTraceIdentities
import UV.StableGreen
import UV.StablePoisson
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import UV.WardBoundaryDecay
import UV.GeneralQED
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Matrix Topology InnerProductSpace RealInnerProductSpace ENNReal Interval

namespace UV

/-! Exact late unnumbered analytic displays, grouped to share one imported
Lean environment. Each section retains the actual source objects and hypotheses. -/

/-! The literal per-component, uniform angular large-radius expansion of
the canonical bare Dirac trace.  The explicit bound has no angular
exception and retains both mass and transfer. -/


theorem ward_diagonal_rational_error_bound {r q A B d m : ℝ}
    (hr : 1 ≤ r) (hq : 0 ≤ q) (hA : |A| ≤ 1)
    (hB : |B| ≤ 3 * q) (hd : |d| ≤ q)
    (hE : r ^ 2 / 4 ≤ r ^ 2 + 2 * r * d + q ^ 2 + m ^ 2) :
    |4 * (A * r ^ 2 + r * B - m ^ 2) /
        ((r ^ 2 + m ^ 2) * (r ^ 2 + 2 * r * d + q ^ 2 + m ^ 2)) -
      4 * A / r ^ 2| ≤ 16 * (5 * q + 3 * m ^ 2 + q ^ 2) / r ^ 3 := by
  let D := r ^ 2 + m ^ 2
  let E := r ^ 2 + 2 * r * d + q ^ 2 + m ^ 2
  have hrp : 0 < r := by linarith
  have hDp : 0 < D := by dsimp [D]; positivity
  have hEp : 0 < E := (by positivity : 0 < r ^ 2 / 4).trans_le hE
  have hDE : r ^ 4 / 4 ≤ D * E := by
    have hh := mul_le_mul (show r ^ 2 ≤ D by dsimp [D]; nlinarith [sq_nonneg m])
      hE (by positivity : 0 ≤ r ^ 2 / 4) hDp.le
    convert hh using 1
    dsimp [D, E]
    ring
  have hEr : r ^ 4 / 4 ≤ E * r ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hE (sq_nonneg r)
    convert hh using 1
    dsimp [E]
    ring
  have hOneA : |1 + A| ≤ 2 := by
    calc
      _ ≤ |(1 : ℝ)| + |A| := abs_add_le _ _
      _ ≤ 2 := by norm_num; linarith
  have hnum : |r * B - (1 + A) * m ^ 2| ≤ 3 * r * q + 2 * m ^ 2 := by
    calc
      _ ≤ |r * B| + |(1 + A) * m ^ 2| := abs_sub _ _
      _ = r * |B| + |1 + A| * m ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hrp, abs_of_nonneg (sq_nonneg m)]
      _ ≤ r * (3 * q) + 2 * m ^ 2 := by gcongr
      _ = _ := by ring
  have hnum₂ : |A * (2 * r * d + (q ^ 2 + m ^ 2))| ≤ 2 * r * q + q ^ 2 + m ^ 2 := by
    have hinner : |2 * r * d + (q ^ 2 + m ^ 2)| ≤ 2 * r * q + q ^ 2 + m ^ 2 := by
      calc
        _ ≤ |2 * r * d| + |q ^ 2 + m ^ 2| := abs_add_le _ _
        _ = 2 * r * |d| + q ^ 2 + m ^ 2 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * r),
            abs_of_nonneg (by positivity : 0 ≤ q ^ 2 + m ^ 2)]
          ring
        _ ≤ _ := by gcongr
    rw [abs_mul]
    exact (mul_le_mul hA hinner (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq
      (one_mul _)
  have hfirst : |(r * B - (1 + A) * m ^ 2) / (D * E)| ≤
      (3 * r * q + 2 * m ^ 2) / (r ^ 4 / 4) := by
    rw [abs_div, abs_of_pos (mul_pos hDp hEp)]
    exact (div_le_div_of_nonneg_right hnum (mul_pos hDp hEp).le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hDE)
  have hsecond : |A * (2 * r * d + (q ^ 2 + m ^ 2)) / (E * r ^ 2)| ≤
      (2 * r * q + q ^ 2 + m ^ 2) / (r ^ 4 / 4) := by
    rw [abs_div, abs_of_pos (mul_pos hEp (sq_pos_of_pos hrp))]
    exact (div_le_div_of_nonneg_right hnum₂ (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hEr)
  have he : 4 * (A * r ^ 2 + r * B - m ^ 2) / (D * E) - 4 * A / r ^ 2 =
      4 * ((r * B - (1 + A) * m ^ 2) / (D * E) -
        A * (2 * r * d + (q ^ 2 + m ^ 2)) / (E * r ^ 2)) := by
    field_simp [ne_of_gt hrp, ne_of_gt hDp, ne_of_gt hEp]
    dsimp [D, E]
    ring
  change |4 * (A * r ^ 2 + r * B - m ^ 2) / (D * E) - 4 * A / r ^ 2| ≤ _
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ 4 * (|(r * B - (1 + A) * m ^ 2) / (D * E)| +
        |A * (2 * r * d + (q ^ 2 + m ^ 2)) / (E * r ^ 2)|) := by
      gcongr
      exact abs_sub _ _
    _ ≤ 4 * ((3 * r * q + 2 * m ^ 2) / (r ^ 4 / 4) +
        (2 * r * q + q ^ 2 + m ^ 2) / (r ^ 4 / 4)) := by gcongr
    _ = 16 * (5 * r * q + 3 * m ^ 2 + q ^ 2) / r ^ 4 := by ring
    _ ≤ 16 * (r * (5 * q + 3 * m ^ 2 + q ^ 2)) / r ^ 4 := by
      have hh := mul_nonneg (sub_nonneg.mpr hr)
        (show 0 ≤ 3 * m ^ 2 + q ^ 2 by positivity)
      gcongr
      nlinarith
    _ = _ := by field_simp [hrp.ne']

/-- Explicit O(r^-3) error, uniform over every unit direction and every
diagonal component of the actual canonical Clifford trace. -/
theorem bareWardLine_diagonal_uniform_angular_bound
    (m : ℝ) (Q : DiracMomentum) {r : ℝ} (hr : 1 ≤ r)
    (hQr : 2 * ‖Q‖ ≤ r) {n : DiracMomentum} (hn : ‖n‖ = 1) (μ : Fin 4) :
    ‖Matrix.trace (bareWardLine m (r • n) μ * bareWardLine m (r • n + Q) μ) -
        ((4 * (2 * n μ ^ 2 - 1) / r ^ 2 : ℝ) : ℂ)‖ ≤
      16 * (5 * ‖Q‖ + 3 * m ^ 2 + ‖Q‖ ^ 2) / r ^ 3 := by
  have hrp : 0 < r := by linarith
  have hnr : ‖r • n‖ = r := by rw [norm_smul, Real.norm_of_nonneg hrp.le, hn, mul_one]
  have hcoord : |n μ| ≤ 1 := by simpa only [Real.norm_eq_abs, hn] using PiLp.norm_apply_le n μ
  have hQcoord : |Q μ| ≤ ‖Q‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le Q μ
  have hd : |⟪n, Q⟫_ℝ| ≤ ‖Q‖ := by simpa only [hn, one_mul] using abs_real_inner_le_norm n Q
  have hA : |2 * n μ ^ 2 - 1| ≤ 1 := by
    rw [abs_le]
    have hs : n μ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hcoord
    constructor <;> nlinarith [sq_nonneg (n μ)]
  have hB : |2 * n μ * Q μ - ⟪n, Q⟫_ℝ| ≤ 3 * ‖Q‖ := by
    calc
      _ ≤ |2 * n μ * Q μ| + |⟪n, Q⟫_ℝ| := abs_sub _ _
      _ = 2 * |n μ| * |Q μ| + |⟪n, Q⟫_ℝ| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ 2 * 1 * ‖Q‖ + ‖Q‖ := by gcongr
      _ = _ := by ring
  have hinner : ⟪r • n, r • n + Q⟫_ℝ = r ^ 2 + r * ⟪n, Q⟫_ℝ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hnr, real_inner_smul_left]
  have hnorm : ‖r • n + Q‖ ^ 2 + m ^ 2 =
      r ^ 2 + 2 * r * ⟪n, Q⟫_ℝ + ‖Q‖ ^ 2 + m ^ 2 := by
    rw [norm_add_sq_real, hnr, real_inner_smul_left]
    ring
  have hlower : r / 2 ≤ ‖r • n + Q‖ := by
    have hh := norm_sub_norm_le (r • n) (-Q)
    rw [norm_neg, sub_neg_eq_add, hnr] at hh
    linarith
  have hE : r ^ 2 / 4 ≤ r ^ 2 + 2 * r * ⟪n, Q⟫_ℝ + ‖Q‖ ^ 2 + m ^ 2 := by
    rw [← hnorm]
    have hh := mul_self_le_mul_self (by positivity : 0 ≤ r / 2) hlower
    nlinarith [sq_nonneg m]
  have hnum : 2 * (r • n) μ * (r • n + Q) μ - ⟪r • n, r • n + Q⟫_ℝ - m ^ 2 =
      (2 * n μ ^ 2 - 1) * r ^ 2 + r * (2 * n μ * Q μ - ⟪n, Q⟫_ℝ) - m ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, hinner]
    ring
  rw [bareWardLine_diagonal_mixed_trace, hnum, hnr, hnorm,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact ward_diagonal_rational_error_bound hr (norm_nonneg Q) hA hB hd hE

theorem bareWardLine_diagonal_uniform_angular_asymptotic (m : ℝ) (Q : DiracMomentum) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ r ≥ R, ∀ n : DiracMomentum, ‖n‖ = 1 →
      ∀ μ : Fin 4,
      ‖Matrix.trace (bareWardLine m (r • n) μ * bareWardLine m (r • n + Q) μ) -
          ((4 * (2 * n μ ^ 2 - 1) / r ^ 2 : ℝ) : ℂ)‖ ≤ C / r ^ 3 := by
  refine ⟨16 * (5 * ‖Q‖ + 3 * m ^ 2 + ‖Q‖ ^ 2), max 1 (2 * ‖Q‖),
    by positivity, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _), ?_⟩
  intro r hr n hn μ
  exact bareWardLine_diagonal_uniform_angular_bound m Q
    ((le_max_left _ _).trans hr) ((le_max_right _ _).trans hr) hn μ

/-- On the source's fixed angular region the same diagonal component has
a uniform inverse-square lower bound beyond one finite radius. -/
theorem bareWardLine_diagonal_fixed_region_lower (m : ℝ) (Q : DiracMomentum) :
    ∃ R > 0, ∀ r ≥ R, ∀ n : DiracMomentum, ‖n‖ = 1 → ∀ μ : Fin 4,
      n μ ^ 2 ≤ 1 / 4 →
      1 / r ^ 2 ≤ ‖Matrix.trace
        (bareWardLine m (r • n) μ * bareWardLine m (r • n + Q) μ)‖ := by
  obtain ⟨C, R, _, hR, hbound⟩ :=
    bareWardLine_diagonal_uniform_angular_asymptotic m Q
  refine ⟨max R C, lt_of_lt_of_le hR (le_max_left _ _), ?_⟩
  intro r hr n hn μ hμ
  have hrR : R ≤ r := (le_max_left _ _).trans hr
  have hCr : C ≤ r := (le_max_right _ _).trans hr
  have hrp : 0 < r := hR.trans_le hrR
  have he := hbound r hrR n hn μ
  have hsmall : C / r ^ 3 ≤ 1 / r ^ 2 := by
    apply (div_le_iff₀ (pow_pos hrp 3)).mpr
    rw [div_mul_eq_mul_div]
    have hh : (1 : ℝ) * r ^ 3 / r ^ 2 = r := by field_simp [hrp.ne']
    rw [hh]
    exact hCr
  have hlead : 2 / r ^ 2 ≤ ‖((4 * (2 * n μ ^ 2 - 1) / r ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg r)),
      ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)
  have ht := norm_sub_norm_le
    ((4 * (2 * n μ ^ 2 - 1) / r ^ 2 : ℝ) : ℂ)
    (Matrix.trace (bareWardLine m (r • n) μ * bareWardLine m (r • n + Q) μ))
  rw [norm_sub_rev] at ht
  have htwice : 2 / r ^ 2 = 2 * (1 / r ^ 2) := by ring
  rw [htwice] at hlead
  linarith



/-! The literal positive massive Green heat density and its relation to the
previously constructed Green measure.  The nonnegative extended integral is
the primary pointwise density.  The real Bochner representative agrees with it
almost everywhere; no assertion of a finite Green value at the origin is made. -/



def stableGreenHeatDensity (m : ℝ) (x : ScalarMomentum) : ℝ :=
  ∫ t, stableHeatKernel t x ∂stableGreenTimeMeasure m

def stableGreenHeatDensityExtended (m : ℝ) (x : ScalarMomentum) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (stableHeatKernel t x) ∂stableGreenTimeMeasure m

theorem stableGreenHeatDensity_nonneg (m : ℝ) (x : ScalarMomentum) :
    0 ≤ stableGreenHeatDensity m x :=
  integral_nonneg (fun t => stableHeatKernel_nonneg t x)

theorem stableGreenHeatDensity_proper_time (m : ℝ) (x : ScalarMomentum) :
    stableGreenHeatDensity m x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) *
        (Real.exp (-‖x‖ ^ 2 / (4 * t)) / (16 * Real.pi ^ 2 * t ^ 2)) := by
  rw [stableGreenHeatDensity, stableGreenTimeMeasure_integral]
  rfl

theorem stableGreenHeatDensityExtended_proper_time (m : ℝ) (x : ScalarMomentum) :
    stableGreenHeatDensityExtended m x =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(m ^ 2) * t) *
        (Real.exp (-‖x‖ ^ 2 / (4 * t)) / (16 * Real.pi ^ 2 * t ^ 2))) := by
  unfold stableGreenHeatDensityExtended stableGreenTimeMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (by unfold stableHeatKernel; fun_prop)]
  congr 1
  funext t
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

theorem stableGreenHeatDensity_measurable {m : ℝ} (hm : 0 < m) :
    Measurable (stableGreenHeatDensity m) := by
  letI := stableGreenTimeMeasure_finite hm
  have h : StronglyMeasurable
      (fun p : ℝ × ScalarMomentum => stableHeatKernel p.1 p.2) := by
    apply Measurable.stronglyMeasurable
    unfold stableHeatKernel
    fun_prop
  exact h.integral_prod_left'.measurable

theorem stableGreenHeatDensityExtended_measurable {m : ℝ} (hm : 0 < m) :
    Measurable (stableGreenHeatDensityExtended m) := by
  letI := stableGreenTimeMeasure_finite hm
  have h : Measurable
      (fun p : ℝ × ScalarMomentum => ENNReal.ofReal (stableHeatKernel p.1 p.2)) := by
    unfold stableHeatKernel
    fun_prop
  exact h.lintegral_prod_left'

theorem stableGreenHeatDensity_slice_integrable_ae {m : ℝ} (hm : 0 < m) :
    ∀ᵐ x : ScalarMomentum, Integrable (fun t => stableHeatKernel t x)
      (stableGreenTimeMeasure m) := by
  letI := stableGreenTimeMeasure_finite hm
  exact (stableHeatKernel_joint_integrable (stableGreenTimeMeasure m)
    (stableGreenTimeMeasure_positive m)).prod_left_ae

theorem stableGreenHeatDensity_ofReal_ae {m : ℝ} (hm : 0 < m) :
    (fun x => ENNReal.ofReal (stableGreenHeatDensity m x)) =ᵐ[volume]
      stableGreenHeatDensityExtended m := by
  filter_upwards [stableGreenHeatDensity_slice_integrable_ae hm] with x hx
  exact ofReal_integral_eq_lintegral_ofReal hx
    (Eventually.of_forall (fun t => stableHeatKernel_nonneg t x))

theorem stableGreenHeatDensityExtended_finite_ae {m : ℝ} (hm : 0 < m) :
    ∀ᵐ x : ScalarMomentum, stableGreenHeatDensityExtended m x < ∞ := by
  filter_upwards [stableGreenHeatDensity_ofReal_ae hm] with x hx
  rw [← hx]
  exact ENNReal.ofReal_lt_top

theorem stableGreenHeatDensity_integrable {m : ℝ} (hm : 0 < m) :
    Integrable (stableGreenHeatDensity m) := by
  letI := stableGreenTimeMeasure_finite hm
  exact (stableHeatKernel_joint_integrable (stableGreenTimeMeasure m)
    (stableGreenTimeMeasure_positive m)).integral_prod_right

theorem stableGreenHeatDensity_mass {m : ℝ} (hm : 0 < m) :
    (∫ x : ScalarMomentum, stableGreenHeatDensity m x) = 1 / m ^ 2 := by
  letI := stableGreenTimeMeasure_finite hm
  have hj := stableHeatKernel_joint_integrable (stableGreenTimeMeasure m)
    (stableGreenTimeMeasure_positive m)
  unfold stableGreenHeatDensity
  rw [← integral_integral_swap hj]
  calc
    _ = ∫ _ : ℝ, (1 : ℝ) ∂stableGreenTimeMeasure m := by
      apply integral_congr_ae
      filter_upwards [stableGreenTimeMeasure_positive m] with t ht
      exact stableHeatKernel_integral ht
    _ = _ := by
      rw [integral_const, measureReal_def, stableGreenTimeMeasure_mass hm]
      simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / m ^ 2),
        smul_eq_mul, mul_one]

theorem stableGreenHeatDensity_characteristic {m : ℝ} (hm : 0 < m)
    (q : ScalarMomentum) :
    (∫ x : ScalarMomentum, stableFourierPhase q x *
      (stableGreenHeatDensity m x : ℂ)) = ((1 / (‖q‖ ^ 2 + m ^ 2) : ℝ) : ℂ) := by
  letI := stableGreenTimeMeasure_finite hm
  have hj := stableHeatKernel_joint_wave_integrable (stableGreenTimeMeasure m)
    (stableGreenTimeMeasure_positive m) q
  calc
    _ = ∫ x : ScalarMomentum, ∫ t,
        stableFourierPhase q x * (stableHeatKernel t x : ℂ) ∂stableGreenTimeMeasure m := by
      congr 1
      funext x
      rw [integral_const_mul, integral_complex_ofReal]
      rfl
    _ = ∫ t, ∫ x : ScalarMomentum,
        stableFourierPhase q x * (stableHeatKernel t x : ℂ) ∂volume
          ∂stableGreenTimeMeasure m := (integral_integral_swap hj).symm
    _ = ∫ t, (Real.exp (-t * ‖q‖ ^ 2) : ℂ) ∂stableGreenTimeMeasure m := by
      apply integral_congr_ae
      filter_upwards [stableGreenTimeMeasure_positive m] with t ht
      exact stableHeatKernel_characteristic ht q
    _ = _ := by
      rw [integral_complex_ofReal]
      have hlap := stableGreenTimeMeasure_exponential_integral m (b := -‖q‖ ^ 2)
        (by nlinarith [sq_nonneg ‖q‖, sq_pos_of_pos hm])
      rw [show m ^ 2 - -‖q‖ ^ 2 = ‖q‖ ^ 2 + m ^ 2 by ring] at hlap
      congr 1
      convert hlap using 1
      congr 1
      funext t
      congr 1
      ring

def stableGreenHeatDensityMeasure (m : ℝ) : Measure ScalarMomentum :=
  volume.withDensity (fun x => ENNReal.ofReal (stableGreenHeatDensity m x))

theorem stableGreenHeatDensityMeasure_integral {m : ℝ} (hm : 0 < m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ScalarMomentum → E) :
    (∫ x, f x ∂stableGreenHeatDensityMeasure m) =
      ∫ x : ScalarMomentum, stableGreenHeatDensity m x • f x := by
  unfold stableGreenHeatDensityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (stableGreenHeatDensity_measurable hm).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (stableGreenHeatDensity_nonneg m _)]

theorem stableGreenHeatDensityMeasure_finite {m : ℝ} (hm : 0 < m) :
    IsFiniteMeasure (stableGreenHeatDensityMeasure m) := by
  constructor
  rw [stableGreenHeatDensityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (stableGreenHeatDensity_integrable hm)
      (Eventually.of_forall (stableGreenHeatDensity_nonneg m))]
  exact ENNReal.ofReal_lt_top

/-- Characteristic-function uniqueness identifies the actual Green measure
with the density given by the literal proper-time heat integral. -/
theorem stableGreenMeasure_eq_heatDensity {m : ℝ} (hm : 0 < m) :
    stableGreenMeasure m = stableGreenHeatDensityMeasure m := by
  letI := stableGreenMeasure_finite hm
  letI := stableGreenHeatDensityMeasure_finite hm
  apply Measure.ext_of_charFun
  funext q
  have hw : (fun x : ScalarMomentum => Complex.exp ((inner ℝ x q : ℂ) * Complex.I)) =
      stableFourierPhase q := by
    funext x
    unfold stableFourierPhase
    rw [real_inner_comm]
    congr 1
    ring
  simp only [charFun_apply, hw]
  rw [stableGreenMeasure_characteristic hm,
    stableGreenHeatDensityMeasure_integral hm]
  simp only [Complex.real_smul]
  simpa only [mul_comm] using (stableGreenHeatDensity_characteristic hm q).symm

/-- The extended nonnegative heat density is valid pointwise, including the
possibility of an infinite value at the spatial origin. -/
theorem stableGreenMeasure_eq_extendedHeatDensity {m : ℝ} (hm : 0 < m) :
    stableGreenMeasure m = volume.withDensity (stableGreenHeatDensityExtended m) := by
  rw [stableGreenMeasure_eq_heatDensity hm, stableGreenHeatDensityMeasure]
  exact withDensity_congr_ae (stableGreenHeatDensity_ofReal_ae hm)

theorem stableGreenMeasure_integral_heatDensity {m : ℝ} (hm : 0 < m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ScalarMomentum → E) :
    (∫ x, f x ∂stableGreenMeasure m) =
      ∫ x : ScalarMomentum, stableGreenHeatDensity m x • f x := by
  rw [stableGreenMeasure_eq_heatDensity hm, stableGreenHeatDensityMeasure_integral hm]

theorem stableGreenHeatDensityExtended_mass {m : ℝ} (hm : 0 < m) :
    (∫⁻ x : ScalarMomentum, stableGreenHeatDensityExtended m x) =
      ENNReal.ofReal (1 / m ^ 2) := by
  calc
    _ = (volume.withDensity (stableGreenHeatDensityExtended m)) univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ = _ := by
      rw [← stableGreenMeasure_eq_extendedHeatDensity hm, stableGreenMeasure_mass hm]

theorem stableGreenHeatDensity_exponential_integrable {m c : ℝ}
    (hm : 0 < m) (hc : 2 * c ^ 2 < m ^ 2) :
    Integrable (fun x : ScalarMomentum => Real.exp (c * ‖x‖) * stableGreenHeatDensity m x) := by
  have h := stableGreenMeasure_exponential_integrable hm hc
  rw [stableGreenMeasure_eq_heatDensity hm, stableGreenHeatDensityMeasure,
    integrable_withDensity_iff_integrable_smul'
      (stableGreenHeatDensity_measurable hm).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simpa only [ENNReal.toReal_ofReal (stableGreenHeatDensity_nonneg m _), smul_eq_mul,
    mul_comm] using h

theorem stableGreenHeatDensity_exponential_integral_le {m c : ℝ}
    (hm : 0 < m) (hc : 2 * c ^ 2 < m ^ 2) :
    (∫ x : ScalarMomentum, Real.exp (c * ‖x‖) * stableGreenHeatDensity m x) ≤
      4 / (m ^ 2 - 2 * c ^ 2) := by
  have h := stableGreenMeasure_exponential_integral_le hm hc
  rw [stableGreenMeasure_eq_heatDensity hm, stableGreenHeatDensityMeasure_integral hm] at h
  simpa only [smul_eq_mul, mul_comm] using h

theorem stableGreenHeatDensityExtended_exponential_integral_le {m c : ℝ}
    (hm : 0 < m) (hc : 2 * c ^ 2 < m ^ 2) :
    (∫⁻ x : ScalarMomentum, ENNReal.ofReal (Real.exp (c * ‖x‖)) *
      stableGreenHeatDensityExtended m x) ≤ ENNReal.ofReal (4 / (m ^ 2 - 2 * c ^ 2)) := by
  calc
    _ = ENNReal.ofReal (∫ x : ScalarMomentum,
        Real.exp (c * ‖x‖) * stableGreenHeatDensity m x) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (stableGreenHeatDensity_exponential_integrable hm hc)
        (Eventually.of_forall (fun x => mul_nonneg (Real.exp_pos _).le
          (stableGreenHeatDensity_nonneg m x)))]
      apply lintegral_congr_ae
      filter_upwards [stableGreenHeatDensity_ofReal_ae hm] with x hx
      rw [← hx, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (stableGreenHeatDensity_exponential_integral_le hm hc)

theorem stableGreenHeatDensity_source_exponential_bound {m c : ℝ}
    (hm : 0 < m) (hc₀ : 0 < c) (hc : c < m / Real.sqrt 2) :
    Integrable (fun x : ScalarMomentum => Real.exp (c * ‖x‖) * stableGreenHeatDensity m x) ∧
    (∫ x : ScalarMomentum, Real.exp (c * ‖x‖) * stableGreenHeatDensity m x) ≤
      4 / (m ^ 2 - 2 * c ^ 2) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcm : c * Real.sqrt 2 < m := (lt_div_iff₀ hs).mp hc
  have hsq := (sq_lt_sq₀ (mul_nonneg hc₀.le hs.le) hm.le).mpr hcm
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hb : 2 * c ^ 2 < m ^ 2 := by nlinarith
  exact ⟨stableGreenHeatDensity_exponential_integrable hm hb,
    stableGreenHeatDensity_exponential_integral_le hm hb⟩



/-! Exact unnumbered radial estimates in the common-cutoff Ward proof.
Every integrability conclusion is derived from the original tensor L1
hypothesis, with the scale and nonnegative line measure retained. -/


theorem wardLaplaceKernel_shifted_product_lower
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    (a : ℝ) (k Q : DiracMomentum) :
    wardLaplaceKernel ρ a ((‖k‖ + ‖Q‖) ^ 2) ^ 2 ≤
      wardLaplaceKernel ρ a (‖k‖ ^ 2) * wardLaplaceKernel ρ a (‖k + Q‖ ^ 2) := by
  have hk : ‖k‖ ^ 2 ≤ (‖k‖ + ‖Q‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (by linarith [norm_nonneg Q])
  have hkQ : ‖k + Q‖ ^ 2 ≤ (‖k‖ + ‖Q‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le k Q)
  have h₁ := wardLaplaceKernel_antitone_nonnegative ρ hp a (sq_nonneg ‖k‖) hk
  have h₂ := wardLaplaceKernel_antitone_nonnegative ρ hp a (sq_nonneg ‖k + Q‖) hkQ
  simpa only [pow_two] using mul_le_mul h₁ h₂
    (wardLaplaceKernel_mass_bounds ρ hp a _).1
    (wardLaplaceKernel_mass_bounds ρ hp a _).1

theorem wardLaplaceKernel_radial_square_integrable
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) :
    IntegrableOn (fun r : ℝ => r * wardLaplaceKernel ρ a (r ^ 2) ^ 2) (Ioi 0) := by
  have h := ((integrableOn_square_substitution
    (fun u => wardLaplaceKernel ρ a u ^ 2)).mp hi).const_mul (1 / 2 : ℝ)
  change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
  exact h.congr (Eventually.of_forall (fun r => by ring))

theorem wardLaplaceKernel_annular_lower
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    (a : ℝ) {R : ℝ} (hR : 0 < R) :
    (3 / 8 : ℝ) * R ^ 2 * wardLaplaceKernel ρ a (R ^ 2) ^ 2 ≤
      ∫ r in (R / 2)..R, r * wardLaplaceKernel ρ a (r ^ 2) ^ 2 := by
  have hc := wardLaplaceKernel_continuous ρ hp a
  have hm : ∀ r ∈ Icc (R / 2) R,
      r * wardLaplaceKernel ρ a (R ^ 2) ^ 2 ≤
        r * wardLaplaceKernel ρ a (r ^ 2) ^ 2 := by
    intro r hr
    have hr0 : 0 ≤ r := (half_pos hR).le.trans hr.1
    have hsq := (sq_le_sq₀ hr0 hR.le).mpr hr.2
    have hh := wardLaplaceKernel_antitone_nonnegative ρ hp a (sq_nonneg r) hsq
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (wardLaplaceKernel_mass_bounds ρ hp a _).1 hh 2) hr0
  have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : R / 2 ≤ R)
    ((continuous_id.mul continuous_const).intervalIntegrable (R / 2) R)
    ((continuous_id.mul ((hc.comp (continuous_id.pow 2)).pow 2)).intervalIntegrable (R / 2) R) hm
  simp only [id_eq, Function.comp_apply] at h
  rw [intervalIntegral.integral_mul_const, integral_id] at h
  convert h using 1
  ring

theorem wardLaplaceKernel_annular_tendsto_zero
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) :
    Tendsto (fun R : ℝ => ∫ r in (R / 2)..R,
      r * wardLaplaceKernel ρ a (r ^ 2) ^ 2) atTop (𝓝 0) := by
  have hir := wardLaplaceKernel_radial_square_integrable ρ a hi
  apply squeeze_zero' (g := fun R : ℝ => ∫ r in Ioi (R / 2),
    r * wardLaplaceKernel ρ a (r ^ 2) ^ 2)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le (by linarith : R / 2 ≤ R)]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg ((half_pos hR).trans hr.1).le (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le (by linarith : R / 2 ≤ R)]
    apply setIntegral_mono_set (hir.mono_set (Ioi_subset_Ioi (half_pos hR).le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg ((half_pos hR).trans hr).le (sq_nonneg _)
    · exact Eventually.of_forall fun r hr => hr.1
  exact (integrable_Ioi_tail_tendsto_zero hir).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))

theorem wardLaplaceKernel_radial_decay_of_tensor
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    (a : ℝ) {m : ℝ} (hm : 0 ≤ m) (Q : DiracMomentum)
    (hH : ∀ μ ν, Integrable (bareWardTensor (wardLaplaceKernel ρ a) m Q μ ν)) :
    Tendsto (fun R : ℝ => R ^ 2 * wardLaplaceKernel ρ a (R ^ 2) ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => ∫ r in (R / 2)..R,
      r * wardLaplaceKernel ρ a (r ^ 2) ^ 2) atTop (𝓝 0) := by
  have hi := wardLaplaceKernel_square_integrable_of_tensor ρ hp a hm Q hH
  exact ⟨(wardLaplaceKernel_square_mul_tendsto_zero ρ hp a hi).comp
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)),
    wardLaplaceKernel_annular_tendsto_zero ρ a hi⟩

theorem wardLaplaceKernel_radial_mixed_integrable
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) :
    IntegrableOn (fun r : ℝ => r * wardLaplaceKernel ρ a (r ^ 2) *
      wardLaplaceKernel ρ a (r ^ 2 / 8)) (Ioi 0) := by
  have hscaled : IntegrableOn (fun u => wardLaplaceKernel ρ a (u / 8) ^ 2) (Ioi 0) := by
    have hh := (integrableOn_Ioi_comp_mul_left_iff
      (fun u => wardLaplaceKernel ρ a u ^ 2) 0 (by norm_num : (0 : ℝ) < 1 / 8)).mpr
      (by simpa only [mul_zero] using hi)
    simpa only [div_eq_mul_inv, one_mul, mul_comm (8 : ℝ)⁻¹] using hh
  have hmajor : IntegrableOn (fun r : ℝ => r * wardLaplaceKernel ρ a (r ^ 2 / 8) ^ 2)
      (Ioi 0) := by
    have hh := ((integrableOn_square_substitution
      (fun u => wardLaplaceKernel ρ a (u / 8) ^ 2)).mp hscaled).const_mul (1 / 2 : ℝ)
    change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
    exact hh.congr (Eventually.of_forall (fun r => by ring))
  apply hmajor.mono'
  · have hF := (wardLaplaceKernel_continuous ρ hp a).measurable
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hF := (wardLaplaceKernel_mass_bounds ρ hp a (r ^ 2)).1
    have hG := (wardLaplaceKernel_mass_bounds ρ hp a (r ^ 2 / 8)).1
    have hmono := wardLaplaceKernel_antitone_nonnegative ρ hp a
      (by positivity : 0 ≤ r ^ 2 / 8) (by nlinarith [sq_nonneg r] : r ^ 2 / 8 ≤ r ^ 2)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hr.le hF) hG)]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono hG) hr.le
    simpa only [pow_two, mul_assoc] using hh

/-- The literal remaining radial integral is finite under the tensor
hypothesis; no independent tail-integrability premise is added. -/
theorem wardLaplaceKernel_radial_mixed_integrable_of_tensor
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    (a : ℝ) {m : ℝ} (hm : 0 ≤ m) (Q : DiracMomentum)
    (hH : ∀ μ ν, Integrable (bareWardTensor (wardLaplaceKernel ρ a) m Q μ ν)) :
    IntegrableOn (fun r : ℝ => r * wardLaplaceKernel ρ a (r ^ 2) *
      wardLaplaceKernel ρ a (r ^ 2 / 8)) (Ioi 0) :=
  wardLaplaceKernel_radial_mixed_integrable ρ hp a
    (wardLaplaceKernel_square_integrable_of_tensor ρ hp a hm Q hH)



end UV
