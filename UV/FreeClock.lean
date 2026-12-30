import UV.FreeExpansion

/-! The reciprocal-metric correction is integrable without a divergent subtraction at zero. The clock has a finite constant term. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

def c₀ (C : ℝ) := √C/56
def shift (C r : ℝ) := (best C r)⁻¹-(c₀ C*r^4)⁻¹
def leading (C r : ℝ) := 1/(3*c₀ C*r^3)
def offset (C : ℝ) := (∫ s in (0:ℝ)..(1/2),shift C s)-leading C (1/2)

theorem c_pos (H : normal C) : 0<c₀ C := div_pos (Real.sqrt_pos.mpr H.1) (by norm_num)

theorem shift_bound {c y M : ℝ} (hc : 0<c) (hy : 0<y) (hm : 0<M) (hr : 0<r)
    (hh : |y/r^4-c|≤M*r^6) (h : c/2≤y/r^4) :
    |y⁻¹-(c*r^4)⁻¹|≤2*M/c^2*r^2 := by
  rw [le_div_iff₀ (by positivity)] at h
  rw [show y⁻¹-(c*r^4)⁻¹= -(y/r^4-c)/(c*y) by field_simp;ring,
    abs_div,abs_neg,abs_of_pos (by positivity : 0<c*y)]
  refine (div_le_div_of_nonneg_right hh (by positivity : 0≤c*y)).trans ?_
  field_simp
  linarith

theorem shift_zero (H : normal C) : Tendsto (shift C) (𝓝[>] 0) (𝓝 0) := by
  let M := 3*√C*37*72*C
  have hc := c_pos H
  have hm : 0<M := by have := H.1;unfold M;positivity
  have hl := (at_zero.pow 2).const_mul (2*M/(c₀ C)^2)
  rw [zero_pow (by decide : 2≠0),mul_zero] at hl
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [best_order H,inside,(best_tip H).eventually (le_mem_nhds (half_lt_self hc))]
    with r he hr hh
  rw [Real.norm_eq_abs]
  exact shift_bound hc (best_pos H hr) hm hr.1 he hh

theorem shift_int (H : normal C) : IntegrableOn (shift C) (Icc 0 1) := by
  refine removable (((best_cont H).mono Ioc_subset_Icc_self).inv₀ (fun _ hr => (best_pos H hr).ne')
    |>.sub ((continuousOn_const.mul (continuousOn_id.pow 4)).inv₀ ?_)) (shift_zero H)
  intro r hr
  exact mul_ne_zero (c_pos H).ne' (pow_ne_zero 4 hr.1.ne')

theorem leading_integral (H : normal C) {a : ℝ} (hr : 0<r) (ha : r≤a) :
    IntervalIntegrable (fun s => (c₀ C*s^4)⁻¹) volume r a ∧
    (∫ s in r..a,(c₀ C*s^4)⁻¹)=leading C r-leading C a := by
  have hs (x : ℝ) (hx : x∈uIcc r a) : 0<x := hr.trans_le ((uIcc_of_le ha ▸ hx).1)
  have hi : IntervalIntegrable (fun s => (c₀ C*s^4)⁻¹) volume r a :=
    intervalIntegral.intervalIntegrable_inv (fun s hu =>
      mul_ne_zero (c_pos H).ne' (pow_ne_zero _ (hs s hu).ne')) (by fun_prop)
  refine ⟨hi,?_⟩
  have hd (s) (hu : s∈uIcc r a) : HasDerivAt (fun x => -leading C x) ((c₀ C*s^4)⁻¹) s := by
    have hp := hs s hu
    have hc := c_pos H
    refine ((((hasDerivAt_const s (1:ℝ)).fun_div ((((hasDerivAt_id' s).pow 3).const_mul
        (3*c₀ C))) (by change 3*c₀ C*s^3≠0;positivity)).neg)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

end UV.FreeSlope
