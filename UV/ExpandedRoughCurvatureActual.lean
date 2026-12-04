import UV.ExpandedNormalWordHeatAssembly
import UV.ContinueRoughCurvatureCoordinate
import Lean.Util.CollectAxioms

/-! The rough-curvature estimate for the actual singular radial heat.

The heat-to-Green identity is product-almost-everywhere.  Distinct
endpoint evaluations preserve null sets, so the identity applies to
every edge and every countable angular routing.  The explicit radial
majorant is obtained in the original radial coordinate from the exact
pointwise Green factorization.
-/

noncomputable section
open Real MeasureTheory Set Filter
open UV.ExpandedNormalWord UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ENNReal BigOperators

namespace UV.RoughCurvature

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem one_add_three_collarDepth {r : ℝ} (hr : 0 < r) :
    1 + 3 * collarDepth r = r ^ (-3 : ℝ) := by
  rw [Real.rpow_neg hr.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  unfold collarDepth
  ring

theorem collarVertexWeight_depth {r : ℝ} (hr : 0 < r) :
    collarVertexWeight (collarDepth r) = r ^ (6 : ℝ) := by
  rw [collarVertexWeight, one_add_three_collarDepth hr, ← Real.rpow_mul hr.le]
  norm_num

theorem collarVertexMajorant_depth {r : ℝ} (hr : 0 < r) :
    collarVertexMajorant (collarDepth r) = r ^ (9 / 2 : ℝ) := by
  rw [collarVertexMajorant, one_add_three_collarDepth hr, ← Real.rpow_mul hr.le]
  norm_num

theorem radial_half_power_identity {r : ℝ} (hr : 0 < r) :
    r ^ 2 * sqrt (1 + 3 * collarDepth r) = r ^ (1 / 2 : ℝ) := by
  rw [sqrt_eq_rpow, one_add_three_collarDepth hr, ← Real.rpow_mul hr.le,
    ← Real.rpow_natCast r 2, ← Real.rpow_add hr]
  norm_num

/-- The exact one-vertex radial constant, in the original radial
measure, follows from the proved Jacobian substitution. -/
theorem radial_half_power_integral :
    (∫⁻ r, ENNReal.ofReal (r ^ (1 / 2 : ℝ)) ∂radialMeasure) =
      ENNReal.ofReal (2 / 3 : ℝ) := by
  calc
    _ = ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (sqrt (1 + 3 * collarDepth r)) := by
      rw [radial_measure_eq_open]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [← ENNReal.ofReal_mul (sq_nonneg r), radial_half_power_identity hr.1]
    _ = ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (collarVertexWeight z) *
        ENNReal.ofReal (sqrt (1 + 3 * z)) :=
      collar_weighted_radial_change (fun z => ENNReal.ofReal (sqrt (1 + 3 * z)))
    _ = ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (collarVertexMajorant z) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hweight : 0 ≤ collarVertexWeight z := by
        unfold collarVertexWeight
        exact rpow_nonneg (by linarith [mem_Ioi.mp hz]) _
      rw [← ENNReal.ofReal_mul hweight, collar_vertex_weight_exact hz.le]
    _ = _ := collarVertexMajorant_integral

/-- The scalar closed Green word, with the original r^-2 insertion
and radial measure, before any change of variables. -/
def radialCyclicWeight {n : ℕ} (r : Fin (n + 1) → ℝ)
    (a : Fin (n + 1) → ℤ → ℂ) (k : Fin (n + 1) → ℤ) : ℝ :=
  ∏ i, (r i) ^ (-2 : ℝ) * ‖a i (k i - k (i + 1))‖ *
    modeRadialGreen (k (i + 1)) (r i) (r (i + 1))

theorem radialCyclicWeight_nonnegative {n : ℕ} (r : Fin (n + 1) → ℝ)
    (a : Fin (n + 1) → ℤ → ℂ) (k : Fin (n + 1) → ℤ)
    (hr : ∀ i, r i ∈ Ioo (0 : ℝ) 1) : 0 ≤ radialCyclicWeight r a k :=
  Finset.prod_nonneg fun i _ => mul_nonneg
    (mul_nonneg (rpow_nonneg (hr i).1.le _) (norm_nonneg _))
    (modeRadialGreen_nonneg _ (hr i) (hr (i + 1)))

theorem radialCyclicWeight_depth {n : ℕ} (r : Fin (n + 1) → ℝ)
    (a : Fin (n + 1) → ℤ → ℂ) (k : Fin (n + 1) → ℤ)
    (hr : ∀ i, 0 < r i) :
    radialCyclicWeight r a k =
      (∏ i, (r i) ^ (-4 : ℝ)) * collarCyclicWeight (fun i => collarDepth (r i)) a k := by
  have hroute : radialCyclicWeight r a k =
      (∏ i, ‖a i (k i - k (i + 1))‖) *
        radialGreenWord (fun _ => 2) (fun i => k (i + 1)) r := by
    simp only [radialCyclicWeight, radialGreenWord, Finset.prod_mul_distrib]
    ring
  rw [hroute, radialGreenWord_factorization (fun _ => 2) (fun i => k (i + 1)) r hr]
  have hvertex (i : Fin (n + 1)) :
      (r i) ^ (-4 : ℝ) * collarVertexWeight (collarDepth (r i)) = (r i) ^ (4 - (2 : ℝ)) := by
    rw [collarVertexWeight_depth (hr i), ← Real.rpow_add (hr i)]
    norm_num
  unfold collarCyclicWeight
  simp only [Finset.prod_mul_distrib]
  have hv : (∏ i, (r i) ^ (-4 : ℝ)) *
      (∏ i, collarVertexWeight (collarDepth (r i))) = ∏ i, (r i) ^ (4 - (2 : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hvertex i
  rw [← hv]
  ring

/-- The actual angular Green sum has an integrable radial majorant
without any measurability hypothesis on the radial profile family. -/
theorem radial_cycle_sum {n : ℕ} (r : Fin (n + 2) → ℝ)
    (hr : ∀ i, r i ∈ Ioo (0 : ℝ) 1) (b : Fin (n + 2) → AngularProfile)
    (hb : ∀ i, fourierCoeff (b i) 0 = 0) :
    (∑' k : Fin (n + 2) → ℤ,
      ENNReal.ofReal (radialCyclicWeight r (fun i => fourierCoeff (b i)) k)) ≤
        ENNReal.ofReal (∏ i, (r i) ^ (1 / 2 : ℝ) *
          (sqrt (1 + Real.pi ^ 2 / 12) * ‖b i‖)) := by
  let D : ℝ := ∏ i, (r i) ^ (-4 : ℝ)
  have hD : 0 ≤ D := Finset.prod_nonneg fun i _ => rpow_nonneg (hr i).1.le _
  have heq (k : Fin (n + 2) → ℤ) :
      ENNReal.ofReal (radialCyclicWeight r (fun i => fourierCoeff (b i)) k) =
        ENNReal.ofReal D * ENNReal.ofReal
          (collarCyclicWeight (fun i => collarDepth (r i)) (fun i => fourierCoeff (b i)) k) := by
    rw [radialCyclicWeight_depth r _ k (fun i => (hr i).1), ENNReal.ofReal_mul hD]
  simp_rw [heq]
  rw [ENNReal.tsum_mul_left]
  have hsum := collar_cycle_sum (fun i => collarDepth (r i))
    (fun i => (collarDepth_in_positive_halfline (hr i)).le) b hb
  refine (mul_le_mul_left' hsum (ENNReal.ofReal D)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hD]
  congr 1
  rw [show D = ∏ i, (r i) ^ (-4 : ℝ) from rfl, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_assoc, collarVertexMajorant_depth (hr i).1, ← Real.rpow_add (hr i).1]
  norm_num

def roughRadialGreenCost {n : ℕ} (b : Fin (n + 1) → ℝ → AngularProfile) : ℝ≥0∞ :=
  ∫⁻ r : Fin (n + 1) → ℝ, ∑' k : Fin (n + 1) → ℤ,
    ENNReal.ofReal (radialCyclicWeight r (fun i => fourierCoeff (b i (r i))) k)
    ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure)

theorem rough_radial_green_bound {n : ℕ} (b : Fin (n + 2) → ℝ → AngularProfile)
    (M : Fin (n + 2) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ r ∂radialMeasure, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ≤ M i) :
    roughRadialGreenCost b ≤
      ENNReal.ofReal (((2 / 3) * sqrt (1 + Real.pi ^ 2 / 12)) ^ (n + 2) * ∏ i, M i) := by
  have hpos : ∀ᵐ r : Fin (n + 2) → ℝ ∂Measure.pi (fun _ => radialMeasure),
      ∀ i, r i ∈ Ioo (0 : ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    apply Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n + 2) => radialMeasure) (i := i)
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  have hprofiles : ∀ᵐ r : Fin (n + 2) → ℝ ∂Measure.pi (fun _ => radialMeasure),
      ∀ i, fourierCoeff (b i (r i)) 0 = 0 ∧ ‖b i (r i)‖ ≤ M i := by
    apply ae_all_iff.mpr
    intro i
    exact Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin (n + 2) => radialMeasure) (i := i) (hb i)
  let C : ℝ := sqrt (1 + Real.pi ^ 2 / 12)
  have hC : 0 ≤ C := sqrt_nonneg _
  calc
    roughRadialGreenCost b ≤ ∫⁻ r : Fin (n + 2) → ℝ,
        ∏ i, ENNReal.ofReal ((r i) ^ (1 / 2 : ℝ) * (C * M i))
        ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure) := by
      apply lintegral_mono_ae
      filter_upwards [hpos, hprofiles] with r hr hp
      rw [← ENNReal.ofReal_prod_of_nonneg
        (fun i _ => mul_nonneg (rpow_nonneg (hr i).1.le _) (mul_nonneg hC (hM i)))]
      exact (radial_cycle_sum r hr (fun i => b i (r i)) (fun i => (hp i).1)).trans
        (ENNReal.ofReal_le_ofReal (Finset.prod_le_prod
          (fun i _ => mul_nonneg (rpow_nonneg (hr i).1.le _)
            (mul_nonneg hC (norm_nonneg _)))
          (fun i _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hp i).2 hC) (rpow_nonneg (hr i).1.le _))))
    _ = _ := by
      rw [UV.network_lintegral_fintype_prod
        (fun _ : Fin (n + 2) => radialMeasure)
        (fun i r => ENNReal.ofReal (r ^ (1 / 2 : ℝ) * (C * M i)))
        (fun i => by fun_prop)]
      have hi (i : Fin (n + 2)) :
          (∫⁻ r, ENNReal.ofReal (r ^ (1 / 2 : ℝ) * (C * M i)) ∂radialMeasure) =
            ENNReal.ofReal ((2 / 3) * C * M i) := by
        have he (r : ℝ) : ENNReal.ofReal (r ^ (1 / 2 : ℝ) * (C * M i)) =
            ENNReal.ofReal (C * M i) * ENNReal.ofReal (r ^ (1 / 2 : ℝ)) := by
          rw [mul_comm, ENNReal.ofReal_mul (mul_nonneg hC (hM i))]
        simp_rw [he]
        rw [lintegral_const_mul _ (by fun_prop), radial_half_power_integral,
          ← ENNReal.ofReal_mul (mul_nonneg hC (hM i))]
        congr 1
        ring
      simp_rw [hi]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        mul_nonneg (mul_nonneg (by norm_num) hC) (hM i)), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]

def roughRadialProperCost {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile) : ℝ≥0∞ :=
  ∫⁻ r : Fin (n + 1) → ℝ, ∑' k : Fin (n + 1) → ℤ,
    (∏ i, ENNReal.ofReal ((r i) ^ (-2 : ℝ) *
      ‖fourierCoeff (b i (r i)) (k i - k (i + 1))‖)) *
    (∫⁻ u : Fin (n + 1) → ℝ, ∏ i,
      ENNReal.ofReal (modeHeatKernel S (k (i + 1)) (u i) (r i) (r (i + 1)))
      ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure))
    ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure)

/-- The original radial cyclic heat integral equals the actual Green
cost.  The radius and durations retain independent Lebesgue measures,
and every integer angular route is included. -/
theorem rough_radial_proper_eq_green {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 2) → ℝ → AngularProfile) :
    roughRadialProperCost S b = roughRadialGreenCost b := by
  unfold roughRadialProperCost modeHeatKernel
  rw [radialHeatData_routing_full
    (fun (k : Fin (n + 2) → ℤ) i => S.index (k (i + 1)))
    (fun k i => S.data (k (i + 1)))]
  unfold roughRadialGreenCost
  apply lintegral_congr_ae
  have hpos : ∀ᵐ r : Fin (n + 2) → ℝ ∂Measure.pi (fun _ => radialMeasure),
      ∀ i, r i ∈ Ioo (0 : ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    apply Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n + 2) => radialMeasure) (i := i)
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hpos] with r hr
  apply tsum_congr
  intro k
  simp_rw [data_kernel_eq_modeRadialGreen S _ (hr _) (hr _)]
  rw [← Finset.prod_mul_distrib]
  unfold radialCyclicWeight
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg
      (mul_nonneg (rpow_nonneg (hr i).1.le _) (norm_nonneg _))
      (modeRadialGreen_nonneg _ (hr i) (hr (i + 1))))]
  apply Finset.prod_congr rfl
  intro i _
  exact (ENNReal.ofReal_mul
    (mul_nonneg (rpow_nonneg (hr i).1.le _) (norm_nonneg _))).symm

/-- The manuscript's exact rough-profile constant for the actual
Friedrichs heat family, in the original radial coordinate. -/
theorem rough_curvature_actual_heat_bound {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 2) → ℝ → AngularProfile)
    (M : Fin (n + 2) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ r ∂radialMeasure, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ≤ M i) :
    roughRadialProperCost S b ≤
      ENNReal.ofReal (((2 / 3) * sqrt (1 + Real.pi ^ 2 / 12)) ^ (n + 2) * ∏ i, M i) := by
  rw [rough_radial_proper_eq_green S b]
  exact rough_radial_green_bound b M hM hb

theorem rough_curvature_canonical_heat_bound {n : ℕ}
    (b : Fin (n + 2) → ℝ → AngularProfile)
    (M : Fin (n + 2) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ r ∂radialMeasure, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ≤ M i) :
    roughRadialProperCost canonicalNormalWordSpectra b ≤
      ENNReal.ofReal (((2 / 3) * sqrt (1 + Real.pi ^ 2 / 12)) ^ (n + 2) * ∏ i, M i) :=
  rough_curvature_actual_heat_bound canonicalNormalWordSpectra b M hM hb

/-- The full nonnegative radial integrand for one angular routing.
The time and radius coordinates remain independent. -/
def roughRadialHeatIntegrand {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile) (k : Fin (n + 1) → ℤ)
    (u r : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  (∏ i, ENNReal.ofReal ((r i) ^ (-2 : ℝ) *
    ‖fourierCoeff (b i (r i)) (k i - k (i + 1))‖)) *
  ∏ i, ENNReal.ofReal (modeHeatKernel S (k (i + 1)) (u i) (r i) (r (i + 1)))

private theorem rough_measurable_radius {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => q.2 i) :=
  (measurable_pi_apply i).comp measurable_snd

private theorem rough_measurable_heat_arguments {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      (q.1 i, (q.2 i, q.2 (i + 1)))) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk
    (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply (i + 1)).comp measurable_snd))

/-- Measurability of every radial Fourier coefficient is the precise
readout hypothesis needed to interchange the original duration-first
trace with its radius-first positive majorant. -/
theorem rough_radial_heat_integrand_measurable {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile)
    (hb : ∀ i ℓ, Measurable (fun r => fourierCoeff (b i r) ℓ))
    (k : Fin (n + 1) → ℤ) :
    Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      roughRadialHeatIntegrand S b k q.1 q.2) := by
  unfold roughRadialHeatIntegrand
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro i _
    have hp : Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
        (q.2 i) ^ (-2 : ℝ)) := by fun_prop
    exact (hp.mul (((hb i (k i - k (i + 1))).comp
      (rough_measurable_radius i)).norm)).ennreal_ofReal
  · apply Finset.measurable_prod
    intro i _
    exact ((modeHeatKernel_measurable S (k (i + 1))).comp
      (rough_measurable_heat_arguments i)).ennreal_ofReal

/-- The original order: the radial cyclic trace at each fixed list of
positive durations, summed over every angular routing, and then the
independent ordinary duration integral. Absolute values are retained
inside the radial integral, yielding a majorant for each signed trace. -/
def roughRadialDurationFirstCost {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile) : ℝ≥0∞ :=
  ∫⁻ u : Fin (n + 1) → ℝ, ∑' k : Fin (n + 1) → ℤ,
    ∫⁻ r : Fin (n + 1) → ℝ, roughRadialHeatIntegrand S b k u r
      ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure)
    ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)

/-- Tonelli is applied to the actual measured Fourier coefficients;
the exchange of times, radii and the countable angular routing sum is
not inferred from an arbitrary nonmeasurable profile family. -/
theorem rough_radial_duration_first_eq {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile)
    (hb : ∀ i ℓ, Measurable (fun r => fourierCoeff (b i r) ℓ)) :
    roughRadialDurationFirstCost S b = roughRadialProperCost S b := by
  have hF (k : Fin (n + 1) → ℤ) := rough_radial_heat_integrand_measurable S b hb k
  unfold roughRadialDurationFirstCost
  rw [lintegral_tsum (fun k => (hF k).lintegral_prod_right'.aemeasurable)]
  calc
    _ = ∑' k : Fin (n + 1) → ℤ,
        ∫⁻ r : Fin (n + 1) → ℝ,
          ∫⁻ u : Fin (n + 1) → ℝ, roughRadialHeatIntegrand S b k u r
            ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)
          ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure) := by
      apply tsum_congr
      intro k
      exact lintegral_lintegral_swap (hF k).aemeasurable
    _ = ∫⁻ r : Fin (n + 1) → ℝ, ∑' k : Fin (n + 1) → ℤ,
        ∫⁻ u : Fin (n + 1) → ℝ, roughRadialHeatIntegrand S b k u r
          ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)
        ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure) :=
      (lintegral_tsum (fun k => (hF k).lintegral_prod_left'.aemeasurable)).symm
    _ = roughRadialProperCost S b := by
      unfold roughRadialProperCost
      apply lintegral_congr_ae
      filter_upwards with r
      apply tsum_congr
      intro k
      unfold roughRadialHeatIntegrand
      exact lintegral_const_mul _ (Finset.measurable_prod _ fun i _ =>
        ((modeHeatKernel_measurable S (k (i + 1))).comp
          (show Measurable (fun u : Fin (n + 1) → ℝ => (u i, (r i, r (i + 1)))) from
            (measurable_pi_apply i).prodMk measurable_const)).ennreal_ofReal)

/-- Source-facing rough-curvature estimate in the original duration
order, for measurable scalar readouts of the actual Friedrichs heat. -/
theorem rough_curvature_duration_first_bound {n : ℕ}
    (b : Fin (n + 2) → ℝ → AngularProfile)
    (hm : ∀ i ℓ, Measurable (fun r => fourierCoeff (b i r) ℓ))
    (M : Fin (n + 2) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ r ∂radialMeasure, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ≤ M i) :
    roughRadialDurationFirstCost canonicalNormalWordSpectra b ≤
      ENNReal.ofReal (((2 / 3) * sqrt (1 + Real.pi ^ 2 / 12)) ^ (n + 2) * ∏ i, M i) := by
  rw [rough_radial_duration_first_eq canonicalNormalWordSpectra b hm]
  exact rough_curvature_canonical_heat_bound b M hM hb

private theorem rough_radial_coordinates_ae (n : ℕ) :
    ∀ᵐ r : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => radialMeasure),
      ∀ i, r i ∈ Ioo (0 : ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  apply Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => radialMeasure) (i := i)
  rw [radial_measure_eq_open]
  exact ae_restrict_mem measurableSet_Ioo

private theorem rough_duration_coordinates_ae (n : ℕ) :
    ∀ᵐ u : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => collarPositiveMeasure),
      ∀ i, 0 < u i := by
  apply ae_all_iff.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => collarPositiveMeasure) (i := i)
    (ae_restrict_mem measurableSet_Ioi)

/-- The original complex scalar route before taking absolute values.
Each insertion retains its Fourier phase inside the radial trace. -/
def roughRadialSignedIntegrand {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile) (k : Fin (n + 1) → ℤ)
    (u r : Fin (n + 1) → ℝ) : ℂ :=
  ∏ i, Complex.ofReal ((r i) ^ (-2 : ℝ)) * fourierCoeff (b i (r i)) (k i - k (i + 1)) *
    (modeHeatKernel S (k (i + 1)) (u i) (r i) (r (i + 1)) : ℂ)

theorem rough_radial_signed_integrand_measurable {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile)
    (hb : ∀ i ℓ, Measurable (fun r => fourierCoeff (b i r) ℓ))
    (k : Fin (n + 1) → ℤ) :
    Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      roughRadialSignedIntegrand S b k q.1 q.2) := by
  unfold roughRadialSignedIntegrand
  apply Finset.measurable_prod
  intro i _
  have hp : Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      (q.2 i) ^ (-2 : ℝ)) := by fun_prop
  have hK := (modeHeatKernel_measurable S (k (i + 1))).comp
    (rough_measurable_heat_arguments i)
  exact (((Complex.measurable_ofReal.comp hp).mul
    ((hb i (k i - k (i + 1))).comp (rough_measurable_radius i))).mul
      (Complex.measurable_ofReal.comp hK))

/-- Positivity of the actual heat kernels identifies the full norm
of a signed route with the positive integrand already estimated. -/
theorem rough_radial_signed_integrand_norm {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile) (k : Fin (n + 1) → ℤ)
    (u r : Fin (n + 1) → ℝ) (hu : ∀ i, 0 < u i)
    (hr : ∀ i, r i ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal ‖roughRadialSignedIntegrand S b k u r‖ =
      roughRadialHeatIntegrand S b k u r := by
  have hK (i : Fin (n + 1)) :
      0 ≤ modeHeatKernel S (k (i + 1)) (u i) (r i) (r (i + 1)) :=
    (S.data (k (i + 1))).heatKernel_nonnegative (hu i) (r i)
      ⟨(hr i).1, (hr i).2.le⟩ (r (i + 1)) ⟨(hr (i + 1)).1, (hr (i + 1)).2.le⟩
  have hp (i : Fin (n + 1)) : 0 ≤ (r i) ^ (-2 : ℝ) :=
    rpow_nonneg (hr i).1.le _
  unfold roughRadialSignedIntegrand roughRadialHeatIntegrand
  rw [norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp i), abs_of_nonneg (hK i)]
  exact ENNReal.ofReal_mul (mul_nonneg (hp i) (norm_nonneg _))

/-- A finite full positive cost proves ordinary Bochner integrability
of each complex angular route on the joint time/radius space. This
prevents an undefined integral from being silently read as zero. -/
theorem rough_radial_signed_integrable {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile)
    (hm : ∀ i ℓ, Measurable (fun r => fourierCoeff (b i r) ℓ))
    (hfinite : roughRadialDurationFirstCost S b < ⊤) (k : Fin (n + 1) → ℤ) :
    Integrable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      roughRadialSignedIntegrand S b k q.1 q.2)
      ((Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)).prod
        (Measure.pi (fun _ : Fin (n + 1) => radialMeasure))) := by
  have hF := rough_radial_signed_integrand_measurable S b hm k
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hF.norm.ennreal_ofReal.aemeasurable]
  have heq :
      (∫⁻ u : Fin (n + 1) → ℝ,
        ∫⁻ r : Fin (n + 1) → ℝ, ENNReal.ofReal ‖roughRadialSignedIntegrand S b k u r‖
          ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure)
        ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)) =
      ∫⁻ u : Fin (n + 1) → ℝ,
        ∫⁻ r : Fin (n + 1) → ℝ, roughRadialHeatIntegrand S b k u r
          ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure)
        ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure) := by
    apply lintegral_congr_ae
    filter_upwards [rough_duration_coordinates_ae (n + 1)] with u hu
    apply lintegral_congr_ae
    filter_upwards [rough_radial_coordinates_ae (n + 1)] with r hr
    exact rough_radial_signed_integrand_norm S b k u r hu hr
  rw [heq]
  apply lt_of_le_of_lt ?_ hfinite
  unfold roughRadialDurationFirstCost
  apply lintegral_mono
  intro u
  exact ENNReal.le_tsum k

/-- The sum of absolute complex radial traces, with the durations
integrated last exactly as in the scalar cyclic-word statement. -/
def roughRadialSignedTraceCost {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile) : ℝ≥0∞ :=
  ∫⁻ u : Fin (n + 1) → ℝ, ∑' k : Fin (n + 1) → ℤ,
    ENNReal.ofReal ‖∫ r : Fin (n + 1) → ℝ, roughRadialSignedIntegrand S b k u r
      ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure)‖
    ∂Measure.pi (fun _ : Fin (n + 1) => collarPositiveMeasure)

theorem rough_radial_signed_trace_le {n : ℕ} (S : NormalWordSpectra)
    (b : Fin (n + 1) → ℝ → AngularProfile) :
    roughRadialSignedTraceCost S b ≤ roughRadialDurationFirstCost S b := by
  unfold roughRadialSignedTraceCost roughRadialDurationFirstCost
  apply lintegral_mono_ae
  filter_upwards [rough_duration_coordinates_ae (n + 1)] with u hu
  apply ENNReal.tsum_le_tsum
  intro k
  have hnorm := enorm_integral_le_lintegral_enorm
    (μ := Measure.pi (fun _ : Fin (n + 1) => radialMeasure))
    (roughRadialSignedIntegrand S b k u)
  simp_rw [← ofReal_norm_eq_enorm] at hnorm
  refine hnorm.trans_eq ?_
  apply lintegral_congr_ae
  filter_upwards [rough_radial_coordinates_ae (n + 1)] with r hr
  exact rough_radial_signed_integrand_norm S b k u r hu hr

/-- Complete measurable scalar-readout conclusion: every angular
route is absolutely integrable on the original joint variables, and
the sum of absolute signed radial traces has the exact stated bound. -/
theorem rough_curvature_source_trace_bound {n : ℕ}
    (b : Fin (n + 2) → ℝ → AngularProfile)
    (hm : ∀ i ℓ, Measurable (fun r => fourierCoeff (b i r) ℓ))
    (M : Fin (n + 2) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ r ∂radialMeasure, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ≤ M i) :
    (∀ k : Fin (n + 2) → ℤ,
      Integrable (fun q : (Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ) =>
        roughRadialSignedIntegrand canonicalNormalWordSpectra b k q.1 q.2)
        ((Measure.pi (fun _ : Fin (n + 2) => collarPositiveMeasure)).prod
          (Measure.pi (fun _ : Fin (n + 2) => radialMeasure)))) ∧
    roughRadialSignedTraceCost canonicalNormalWordSpectra b ≤
      ENNReal.ofReal (((2 / 3) * sqrt (1 + Real.pi ^ 2 / 12)) ^ (n + 2) * ∏ i, M i) := by
  have hbound := rough_curvature_duration_first_bound b hm M hM hb
  refine ⟨fun k => rough_radial_signed_integrable canonicalNormalWordSpectra b hm
      (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top) k, ?_⟩
  exact (rough_radial_signed_trace_le canonicalNormalWordSpectra b).trans hbound

/-- The one-insertion diagonal uses the actual pointwise heat diagonal.
It does not specialize the two-endpoint a.e. Green identity. -/
def roughRadialOneInsertion (S : NormalWordSpectra) (b : ℝ → AngularProfile)
    (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r, ∑' j : ℤ,
    ENNReal.ofReal (r ^ (-2 : ℝ) * ‖fourierCoeff (b r) 0‖) *
      ENNReal.ofReal (modeHeatKernel S j t r r) ∂radialMeasure

theorem rough_curvature_actual_one_insertion (S : NormalWordSpectra)
    (b : ℝ → AngularProfile) (hb : ∀ᵐ r ∂radialMeasure, fourierCoeff (b r) 0 = 0)
    (t : ℝ) : roughRadialOneInsertion S b t = 0 := by
  unfold roughRadialOneInsertion
  calc
    _ = ∫⁻ (_r : ℝ), (0 : ℝ≥0∞) ∂radialMeasure := by
      apply lintegral_congr_ae
      filter_upwards [hb] with r hr
      simp only [hr, norm_zero, mul_zero, ENNReal.ofReal_zero, zero_mul, tsum_zero]
    _ = 0 := by simp

end UV.RoughCurvature

/-! Ordinary source-compile presence and shared transitive-axiom gate. -/
run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the actual rough-curvature proof audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
      `UV.RoughCurvature.one_add_three_collarDepth,
      `UV.RoughCurvature.collarVertexWeight_depth,
      `UV.RoughCurvature.collarVertexMajorant_depth,
      `UV.RoughCurvature.radial_half_power_identity,
      `UV.RoughCurvature.radial_half_power_integral,
      `UV.RoughCurvature.radialCyclicWeight_nonnegative,
      `UV.RoughCurvature.radialCyclicWeight_depth,
      `UV.RoughCurvature.radial_cycle_sum,
      `UV.RoughCurvature.rough_radial_green_bound,
      `UV.RoughCurvature.rough_radial_proper_eq_green,
      `UV.RoughCurvature.rough_curvature_actual_heat_bound,
      `UV.RoughCurvature.rough_curvature_canonical_heat_bound,
      `UV.RoughCurvature.rough_radial_heat_integrand_measurable,
      `UV.RoughCurvature.rough_radial_duration_first_eq,
      `UV.RoughCurvature.rough_curvature_duration_first_bound,
      `UV.RoughCurvature.rough_radial_signed_integrand_measurable,
      `UV.RoughCurvature.rough_radial_signed_integrand_norm,
      `UV.RoughCurvature.rough_radial_signed_integrable,
      `UV.RoughCurvature.rough_radial_signed_trace_le,
      `UV.RoughCurvature.rough_curvature_source_trace_bound,
      `UV.RoughCurvature.rough_curvature_actual_one_insertion
    ]
  for name in roots do
    unless env.contains name do throwError "Missing actual rough-curvature theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RoughCurvature).isPrefixOf name ||
        name.toString.startsWith "_private.UV.ExpandedRoughCurvatureActual" ||
        name.toString.startsWith "_private.UV.ContinueRoughCurvature"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved actual rough-curvature axiom {name}"
  Lean.logInfo m!"Actual rough-curvature public roots: {roots.size}"
  Lean.logInfo m!"Actual rough-curvature compiled declarations: {names.length}"
  Lean.logInfo m!"Actual rough-curvature transitive axioms: {state.axioms.toList}"
