import UV.EditionRanksArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Averaging the conditional bound over the first A4 radial defect
a = 1 - |Y|² in dimensions three and four. -/
noncomputable section
namespace UV.EditionArea
open MeasureTheory MeasureTheory.Measure Real Set Metric
open scoped ENNReal

def slice (c b α δ a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (b * a^α * √(1-a)) * conditional c α a (√(1-a)) δ

def jointProb (c b α δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ a in Ioo 0 1, slice c b α δ a

private theorem rim_slice {a δ c b α : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hd : 0 < δ) (hδ : δ ≤ 1) (ha : a ∈ Ioc 0 δ) :
    slice c b α δ a ≤ ENNReal.ofReal (b * ceiling c α * δ^2) := by
  have ha' := ha.2.trans hδ
  have hh : a = 1 - (√(1-a))^2 := by rw [Real.sq_sqrt (by linarith)]; ring
  have hn := ceiling_nonneg hc α
  have he := (uniform_bound ha.1.le hh hd hδ hc hα)
  have hp : b * a^α * √(1-a) ≤ b := by
    have hnn := ha.1
    exact (mul_le_of_le_one_right (by positivity) (sqrt_le_one.mpr (by linarith))).trans
      (mul_le_of_le_one_right hb (Real.rpow_le_one ha.1.le ha' hα))
  have hq : δ ^ (min 3 (α+2)) ≤ δ^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hd hδ (le_min (by norm_num) (by linarith))
  unfold slice
  rw [mul_assoc b (ceiling c α), ENNReal.ofReal_mul (q := ceiling c α * δ^2) hb]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hp)
    ((he.1.trans he.2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq hn)))

private theorem bulk_slice {a δ c b α : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hd : 0 < δ) (ha : a ∈ Ioc δ 1) :
    slice c b α δ a ≤ ENNReal.ofReal (b * ceiling c α * δ^3 * a^(2*α-1)) := by
  have ha' := hd.trans ha.1
  have hh : a = 1 - (√(1-a))^2 := by rw [Real.sq_sqrt (by linarith [ha.2])]; ring
  have hp : b * a^α * √(1-a) ≤ b * a^α :=
    mul_le_of_le_one_right (by positivity) (sqrt_le_one.mpr (by linarith))
  have he := (disk_bound ha'.le hh hd hc hα).trans
    (ENNReal.ofReal_le_ofReal (large_rim ha' hd hc hα ha.1.le))
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hp) he).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),show 2*α-1 = α+(α-1) by ring, Real.rpow_add ha']
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private theorem near_origin {δ c b α : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hd : 0 < δ) (hδ : δ ≤ 1) :
    (∫⁻ a in Ioc 0 δ, slice c b α δ a) ≤ ENNReal.ofReal (b * ceiling c α * δ ^ 3) := by
  refine (setLIntegral_mono' measurableSet_Ioc (fun a ha => rim_slice hc hb hα hd hδ ha)).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul' hd.le]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private theorem split_joint {δ c b α : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hd : 0 < δ) (hδ : δ ≤ 1) :
    jointProb c b α δ ≤ ENNReal.ofReal (b * ceiling c α * δ ^ 3) +
    ENNReal.ofReal (b * ceiling c α * δ ^ 3) * ∫⁻ a in Ioc δ 1, ENNReal.ofReal (a^(2*α-1)) := by
  have hs : Ioo (0:ℝ) 1 ⊆ Ioc 0 δ ∪ Ioc δ 1 := by
    rw [Ioc_union_Ioc_eq_Ioc hd.le hδ]
    exact Ioo_subset_Ioc_self
  refine ((lintegral_mono_set hs).trans (lintegral_union_le (slice c b α δ) _ _)).trans
    (add_le_add (near_origin hc hb hα hd hδ) ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hn := ceiling_nonneg hc α
  apply setLIntegral_mono' measurableSet_Ioc
  intro a ha
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact bulk_slice hc hb hα hd ha

/-- n = 3, including the logarithmic cost from integrating the first velocity. -/
theorem joint_three {δ c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 < δ) (hδ : δ ≤ 1) :
    jointProb c b 0 δ ≤ ENNReal.ofReal (b * ceiling c 0 * δ^3 * (1 + log (1/δ))) := by
  refine (split_joint hc hb le_rfl hd hδ).trans ?_
  simp only [show 2*(0:ℝ)-1 = -1 by norm_num,Real.rpow_neg_one]
  have hi : IntegrableOn (fun a : ℝ => a⁻¹) (Ioc δ 1) :=
    (continuousOn_id.inv₀ (s := Icc δ 1) (fun _ h => (hd.trans_le h.1).ne')).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hp : 0 ≤ᶠ[ae (volume.restrict (Ioc δ 1))] (fun a : ℝ => a⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact (inv_pos.mpr (hd.trans ha.1)).le
  have hn := ceiling_nonneg hc 0
  have hl := Real.log_nonneg ((one_le_div hd).mpr hδ)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,
    ← intervalIntegral.integral_of_le hδ, integral_inv_of_pos hd zero_lt_one, mul_add, mul_one,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity :
      0 ≤ b * ceiling c 0 * δ ^ 3)]

/-- n = 4, with no logarithmic loss. -/
theorem joint_four {δ c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 < δ) (hδ : δ ≤ 1) :
    jointProb c b (1/2) δ ≤ ENNReal.ofReal (2 * (b * ceiling c (1/2) * δ^3)) := by
  refine (split_joint hc hb (show (0:ℝ) ≤ 1/2 by norm_num) hd hδ).trans ?_
  have hn := ceiling_nonneg hc (1/2)
  rw [show 2*(1/2:ℝ)-1 = 0 by norm_num]
  simp only [Real.rpow_zero, ENNReal.ofReal_one, setLIntegral_const, one_mul, Real.volume_Ioc]
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add le_rfl (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (by linarith)))

end UV.EditionArea
