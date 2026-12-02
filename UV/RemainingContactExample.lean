import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! The explicit positive-limit profile following `eq:OQED-contact-norm-test`.
Bounded radial flux and a nonzero limiting damper do not imply absolute tensor
integrability: the positive first-derivative contribution has infinite mass. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace UV

def nonzeroLimitContactExponent (u : ℝ) : ℝ := 1 - 1 / (1 + u)

def nonzeroLimitContactDamper (u : ℝ) : ℝ := Real.exp (-nonzeroLimitContactExponent u)

def rationalContactTail (u : ℝ) : ℝ := u / (1 + u) ^ 2

theorem nonzeroLimitContactExponent_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt nonzeroLimitContactExponent (1 / (1 + u) ^ 2) u := by
  have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
  have h := (hasDerivAt_const u (1 : ℝ)).sub (hd.inv (by linarith))
  convert h using 1
  · ext x
    simp [nonzeroLimitContactExponent]
  · ring

theorem nonzeroLimitContactExponent_secondDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => 1 / (1 + x) ^ 2) (-2 / (1 + u) ^ 3) u := by
  have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
  have hne : 1 + u ≠ 0 := by linarith
  have h := (hd.pow 2).inv (pow_ne_zero 2 hne)
  convert h using 1
  · ext x
    simp
  · dsimp only [Pi.pow_apply]
    field_simp [hne]
    ring

theorem nonzeroLimitContactDamper_limit :
    Tendsto nonzeroLimitContactDamper atTop (𝓝 (Real.exp (-1))) := by
  have hd : Tendsto (fun u : ℝ => 1 + u) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have he : Tendsto nonzeroLimitContactExponent atTop (𝓝 1) := by
    change Tendsto (fun u : ℝ => 1 - 1 / (1 + u)) atTop (𝓝 1)
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
        (hd.const_div_atTop 1))
  exact Real.continuous_exp.continuousAt.tendsto.comp he.neg

theorem nonzeroLimitContactDamper_limit_pos : 0 < Real.exp (-1) := Real.exp_pos _

/-- The exact scalar radial flux is bounded even though the norm tail diverges. -/
theorem nonzeroLimitContactExponent_flux_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u ^ 2 / (1 + u) ^ 2 ∧ u ^ 2 / (1 + u) ^ 2 ≤ 1 := by
  constructor
  · positivity
  · apply (div_le_one (sq_pos_of_pos (by linarith : 0 < 1 + u))).2
    nlinarith

theorem rationalContactTail_inverse_lower {u : ℝ} (hu : 1 ≤ u) :
    1 / u ≤ 4 * rationalContactTail u := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  unfold rationalContactTail
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hu0 (sq_pos_of_pos (by linarith : 0 < 1 + u))).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 3 * u + 1)]

theorem rationalContactTail_not_integrable (R : ℝ) :
    ¬ IntegrableOn rationalContactTail (Ioi R) := by
  intro hi
  have hiM : IntegrableOn rationalContactTail (Ioi (max R 1)) :=
    hi.mono_set (Ioi_subset_Ioi (le_max_left R 1))
  have hsmall : IntegrableOn (fun u : ℝ => 1 / u) (Ioi (max R 1)) := by
    apply (hiM.const_mul 4).mono' (measurable_const.div measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := (le_max_right R 1).trans hu.le
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    dsimp only [id_eq]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / u)]
    exact rationalContactTail_inverse_lower hu1
  have hpow : IntegrableOn (fun u : ℝ => u ^ (-1 : ℝ)) (Ioi (max R 1)) := by
    simpa [Real.rpow_neg_one] using hsmall
  have hfalse := (integrableOn_Ioi_rpow_iff
    (lt_of_lt_of_le zero_lt_one (le_max_right R 1))).1 hpow
  exact (lt_irrefl (-1 : ℝ)) hfalse

/-- The divergence is genuinely infinite as a nonnegative integral. -/
theorem rationalContactTail_lintegral_eq_top {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ u : ℝ in Ioi R, ENNReal.ofReal (rationalContactTail u)) = ∞ := by
  by_contra hfin
  apply rationalContactTail_not_integrable R
  apply (lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable rationalContactTail (volume.restrict (Ioi R)) from
      (measurable_id.div ((measurable_const.add measurable_id).pow_const 2)).aestronglyMeasurable)
    ?_).1 hfin
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  unfold rationalContactTail
  have hu0 : 0 ≤ u := hR.trans hu.le
  positivity

/-- The negative logarithm is exactly the announced exponent. -/
theorem nonzeroLimitContactDamper_neg_log (u : ℝ) :
    -Real.log (nonzeroLimitContactDamper u) = nonzeroLimitContactExponent u := by
  simp [nonzeroLimitContactDamper]

def nonzeroLimitContactNormProfile (u : ℝ) : ℝ :=
  max |1 / (1 + u) ^ 2| |1 / (1 + u) ^ 2 + 2 * u * (-2 / (1 + u) ^ 3)|

/-- The exact radial/tangential norm profile for this positive-limit damper
has an infinite weighted tail, despite its bounded trace flux. -/
theorem nonzeroLimitContactNormProfile_lintegral_eq_top {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ u : ℝ in Ioi R, ENNReal.ofReal (u * nonzeroLimitContactNormProfile u)) = ∞ := by
  apply top_unique
  rw [← rationalContactTail_lintegral_eq_top hR]
  apply setLIntegral_mono' measurableSet_Ioi
  intro u hu
  apply ENNReal.ofReal_le_ofReal
  have hu0 : 0 ≤ u := hR.trans hu.le
  calc
    rationalContactTail u = u * (1 / (1 + u) ^ 2) := by unfold rationalContactTail; ring
    _ ≤ u * |1 / (1 + u) ^ 2| := mul_le_mul_of_nonneg_left (le_abs_self _) hu0
    _ ≤ u * nonzeroLimitContactNormProfile u :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hu0

end UV
