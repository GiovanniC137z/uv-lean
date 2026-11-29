import UV.ContinueOmegaResultContactTheta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The normal dimension is 248. The radial heat estimate is integrated against
the full curvature contact on a fixed Euclidean sector plane. -/

noncomputable section
open MeasureTheory Set Real Filter
namespace UV.RadialSinglet

/-- Density of the radial law after insertion of the inverse fourth power. -/
def contactDensity (r : ℝ) : ℝ := 248 * r ^ 243

theorem contactDensity_eq {r : ℝ} (hr : 0 < r) :
    contactDensity r = (r ^ 4)⁻¹ * (248 * r ^ 247) := by
  unfold contactDensity
  field_simp

/-- The two-sided comparison profile for the radial Neumann heat diagonal. -/
def radialProfile (t r : ℝ) : ℝ := (t ^ 124 * (1 + r ^ 2 / t) ^ (247 / 2 : ℝ))⁻¹

def radialTrace (K : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, contactDensity r * K t r

private def shape (z : ℝ) : ℝ := z ^ 243 / (1 + z ^ 2) ^ (247 / 2 : ℝ)

private theorem shape_continuous : Continuous shape := by
  unfold shape
  exact (continuous_id.pow 243).div
    ((continuous_const.add (continuous_id.pow 2)).rpow_const (fun z => Or.inl (by positivity)))
    (fun z => (rpow_pos_of_pos (by positivity) _).ne')

private theorem shape_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ shape z := by
  unfold shape
  positivity

private theorem shape_tail {z : ℝ} (hz : 1 ≤ z) : shape z ≤ z ^ (-4 : ℝ) := by
  have hp : 0 < z := zero_lt_one.trans_le hz
  have he : (z ^ 2) ^ (247 / 2 : ℝ) = z ^ (247 : ℕ) := by
    rw [←rpow_natCast z 2, ←rpow_mul hp.le]
    norm_num
  unfold shape
  calc
    _ ≤ z ^ 243 / (z ^ 2) ^ (247 / 2 : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact rpow_le_rpow (sq_nonneg z) (le_add_of_nonneg_left zero_le_one) (by norm_num)
    _ = z ^ (-4 : ℝ) := by
      rw [he, rpow_neg hp.le]
      norm_num
      field_simp

private theorem shape_integrable : IntegrableOn shape (Ioi 0) := by
  have hi : IntegrableOn shape (Ioc 0 1) := shape_continuous.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ht : IntegrableOn shape (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one).mono'
      shape_continuous.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (shape_nonneg (zero_le_one.trans hz.le))]
    exact shape_tail hz.le
  simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using hi.union ht

private theorem shape_mass_pos : 0 < ∫ z in (0 : ℝ)..1, shape z := by
  apply intervalIntegral.integral_pos zero_lt_one shape_continuous.continuousOn
  · exact fun z hz => shape_nonneg hz.1.le
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num [shape]; positivity⟩

/-- Rescaling in the weighted integral keeps its moving upper endpoint. -/
theorem radialTrace_rescale {t : ℝ} (ht : 0 < t) :
    radialTrace radialProfile t =
      (248 / t ^ 2) * ∫ z in (0 : ℝ)..(√t)⁻¹, shape z := by
  let s := √t
  have hs : 0 < s := sqrt_pos.2 ht
  have hs2 : s ^ 2 = t := sq_sqrt ht.le
  have h (r : ℝ) : contactDensity r * radialProfile t r =
      (248 / t ^ 2 * s⁻¹) * shape (s⁻¹ * r) := by
    have he : (s⁻¹ * r)^2 = r^2 / t := by rw [←hs2]; field_simp
    unfold shape contactDensity radialProfile
    rw [he, ←hs2, mul_pow]
    have hp : 0 < (1 + r ^ 2 / s ^ 2) ^ (247 / 2 : ℝ) := rpow_pos_of_pos (by positivity) _
    field_simp
  unfold radialTrace
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left shape (inv_ne_zero hs.ne')]
  simp only [inv_inv, mul_zero, mul_one, smul_eq_mul]
  field_simp
  rfl

/-- The shared contact costs exactly two inverse powers of heat time
on singlets. Both constants are independent of the time. -/
theorem radialTrace_profile_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      a / t ^ 2 ≤ radialTrace radialProfile t ∧ radialTrace radialProfile t ≤ b / t ^ 2 := by
  let A := ∫ z in (0 : ℝ)..1, shape z
  let B := ∫ z in Ioi (0 : ℝ), shape z
  have hupper {v : ℝ} (hv : 0 ≤ v) : (∫ z in (0 : ℝ)..v, shape z) ≤ B := by
    rw [intervalIntegral.integral_of_le hv]
    exact setIntegral_mono_set shape_integrable
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz => shape_nonneg hz.le)
      (Eventually.of_forall fun _ hz => hz.1)
  have hAB : A ≤ B := hupper zero_le_one
  refine ⟨248 * A, 248 * B, mul_pos (by norm_num) shape_mass_pos,
    mul_pos (by norm_num) (shape_mass_pos.trans_le hAB), ?_⟩
  intro t ht
  have hs := sqrt_pos.2 ht.1
  have hv : 1 ≤ (√t)⁻¹ := (one_le_inv₀ hs).2 (by simpa using sqrt_le_sqrt ht.2)
  have hl : A ≤ ∫ z in (0 : ℝ)..(√t)⁻¹, shape z :=
    intervalIntegral.integral_mono_interval le_rfl zero_le_one hv
      ((ae_restrict_mem measurableSet_Ioc).mono fun z hz => shape_nonneg hz.1.le)
      (shape_continuous.intervalIntegrable _ _)
  rw [radialTrace_rescale ht.1]
  have hpos : 0 ≤ 248 / t ^ 2 := by positivity
  constructor
  · simpa only [div_eq_mul_inv, mul_right_comm (248 : ℝ) A] using mul_le_mul_of_nonneg_left hl hpos
  · simpa only [div_eq_mul_inv, mul_right_comm (248 : ℝ) B] using
      mul_le_mul_of_nonneg_left (hupper (inv_nonneg.mpr hs.le)) hpos

end UV.RadialSinglet
