import UV.ExpandedBoundedRadialKernel
import UV.ExpandedNormalWordNeutralGreen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The literal neutral Green kernel acts on the actual radial L²
space. Its bounded integral operator is symmetric and compact, and its
responses have continuous representatives with both Dirichlet traces. -/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode
open UV.RoughCurvature (neutralCollarGreen)
open UV.ExpandedNormalWord
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology

namespace UV.ExpandedNeutralRadial

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

def neutralKernel (r s : ℝ) : ℝ :=
  if r ∈ Ioc (0 : ℝ) 1 ∧ s ∈ Ioc (0 : ℝ) 1 then neutralCollarGreen r s else 0

theorem neutralKernel_symm (r s : ℝ) : neutralKernel r s = neutralKernel s r := by
  by_cases hr : r ∈ Ioc (0 : ℝ) 1 <;> by_cases hs : s ∈ Ioc (0 : ℝ) 1 <;>
    simp [neutralKernel, hr, hs, neutralCollarGreen, min_comm, max_comm]

theorem neutralKernel_measurable : Measurable (fun p : ℝ × ℝ => neutralKernel p.1 p.2) := by
  have h : Measurable (fun p : ℝ × ℝ => neutralCollarGreen p.1 p.2) := by
    unfold neutralCollarGreen
    fun_prop
  exact h.ite (measurableSet_Ioc.prod measurableSet_Ioc) measurable_const

theorem neutralGreen_bounds {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 ≤ neutralCollarGreen r s ∧ neutralCollarGreen r s ≤ 1 := by
  let a := min r s
  let b := max r s
  have ha : 0 ≤ a := le_min hr.1.le hs.1.le
  have hb : 0 < b := hr.1.trans_le (le_max_left r s)
  have hb1 : b ≤ 1 := max_le hr.2 hs.2
  have hab : a ≤ b := (min_le_left r s).trans (le_max_left r s)
  have hsq : b ^ 2 ≤ 1 := pow_le_one₀ hb.le hb1
  have hinv : 1 ≤ b⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hb]
    simpa using hb1
  have hright : 0 ≤ b⁻¹ - b ^ 2 := by linarith
  have hmul : a ^ 2 * b⁻¹ ≤ b := by
    calc
      _ ≤ b ^ 2 * b⁻¹ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ha hab 2) (inv_nonneg.mpr hb.le)
      _ = b := by field_simp
  change 0 ≤ a ^ 2 * (b⁻¹ - b ^ 2) / 3 ∧ a ^ 2 * (b⁻¹ - b ^ 2) / 3 ≤ 1
  constructor
  · positivity
  · have hle : a ^ 2 * (b⁻¹ - b ^ 2) ≤ a ^ 2 * b⁻¹ :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
    linarith

theorem neutralGreen_tip_bound {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) : neutralCollarGreen r s ≤ min r s / 3 := by
  let a := min r s
  let b := max r s
  have ha : 0 ≤ a := le_min hr.1.le hs.1.le
  have hb : 0 < b := hr.1.trans_le (le_max_left r s)
  have hab : a ≤ b := (min_le_left r s).trans (le_max_left r s)
  have hmul : a ^ 2 * b⁻¹ ≤ a := by
    calc
      _ ≤ (a * b) * b⁻¹ := mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hab)]) (inv_nonneg.mpr hb.le)
      _ = a := by field_simp
  change a ^ 2 * (b⁻¹ - b ^ 2) / 3 ≤ a / 3
  have hle : a ^ 2 * (b⁻¹ - b ^ 2) ≤ a ^ 2 * b⁻¹ :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
  linarith

theorem neutralKernel_tip_bound {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    ‖neutralKernel r s‖ ≤ r / 3 := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · rw [neutralKernel, if_pos ⟨hr, hs⟩,
      Real.norm_of_nonneg (neutralGreen_bounds hr hs).1]
    exact (neutralGreen_tip_bound hr hs).trans (div_le_div_of_nonneg_right (min_le_left r s) (by norm_num))
  · simp only [neutralKernel, hs, and_false, if_false, norm_zero]
    exact div_nonneg hr.1.le (by norm_num)

theorem neutralKernel_bound (r s : ℝ) : ‖neutralKernel r s‖ ≤ 1 := by
  unfold neutralKernel
  split_ifs with h
  · rw [Real.norm_of_nonneg (neutralGreen_bounds h.1 h.2).1]
    exact (neutralGreen_bounds h.1 h.2).2
  · norm_num

theorem neutralKernel_continuous (s : ℝ) : Continuous (fun r => neutralKernel r s) := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · let q (x : ℝ) := max 0 (min x 1)
    have hq : Continuous q := continuous_const.max (continuous_id.min continuous_const)
    have hmin : Continuous (fun x => neutralLeft (min (q x) s)) :=
      (hq.min continuous_const).pow 2
    have hmax : Continuous (fun x => neutralRight (max (q x) s)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact ContinuousAt.comp (f := fun y : ℝ => max (q y) s) (x := x)
        (neutralRight_hasDerivAt (hs.1.trans_le (le_max_right (q x) s))).continuousAt
        (hq.max continuous_const).continuousAt
    have h := (hmin.mul hmax).div_const 3
    convert h using 1
    ext x
    by_cases h₀ : 0 < x
    · by_cases h₁ : x ≤ 1
      · simp [neutralKernel, hs, h₀, h₁, neutralCollarGreen,
          neutralLeft, neutralRight, q, max_eq_right h₀.le]
      · have hq₁ : q x = 1 := by simp [q, min_eq_right (le_of_not_ge h₁)]
        have hd := (neutralCollarGreen_dirichlet_values s ⟨hs.1.le, hs.2⟩).2
        simpa [neutralKernel, hs, h₁, hq₁, neutralCollarGreen,
          neutralLeft, neutralRight] using hd.symm
    · have hq₀ : q x = 0 := max_eq_left ((min_le_left ..).trans (le_of_not_gt h₀))
      have hd := (neutralCollarGreen_dirichlet_values s ⟨hs.1.le, hs.2⟩).1
      simpa [neutralKernel, hs, h₀, hq₀, neutralCollarGreen,
        neutralLeft, neutralRight] using hd.symm
  · simpa [neutralKernel, hs] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

def neutralGreenOperator : RealRadialL2 →L[ℝ] RealRadialL2 :=
  ExpandedBoundedRadialKernel.kernelOperator neutralKernel 1
    neutralKernel_measurable neutralKernel_bound

def neutralResponse (f : RealRadialL2) (r : ℝ) : ℝ :=
  ∫ s, neutralKernel r s * f s ∂radialMeasure

theorem neutralGreenOperator_coe (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, neutralGreenOperator f r = neutralResponse f r :=
  ExpandedBoundedRadialKernel.kernelOperator_coe _ _ _ _ f

theorem neutralGreenOperator_symmetric : neutralGreenOperator.toLinearMap.IsSymmetric :=
  ExpandedBoundedRadialKernel.kernelOperator_symmetric _ _ _ _ neutralKernel_symm

theorem neutralGreenOperator_compact : IsCompactOperator neutralGreenOperator :=
  ExpandedBoundedRadialKernel.kernelOperator_compact _ _ _ _

theorem neutralGreenOperator_square_columns {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) :
    Summable (fun i => ‖neutralGreenOperator (b i)‖ ^ 2) :=
  ExpandedBoundedRadialKernel.kernelOperator_square_columns _ _ _ _ b

theorem neutralResponse_continuous (f : RealRadialL2) : Continuous (neutralResponse f) := by
  apply continuous_of_dominated (bound := fun s => 1 * ‖f s‖)
  · intro r
    exact ((neutralKernel_measurable.comp (measurable_const.prodMk measurable_id)).mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  · exact fun r => Eventually.of_forall fun s => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (neutralKernel_bound r s) (norm_nonneg _)
  · exact ((Lp.memLp f).integrable (by norm_num)).norm.const_mul _
  · exact Eventually.of_forall fun s => (neutralKernel_continuous s).mul continuous_const

theorem neutralResponse_dirichlet (f : RealRadialL2) :
    neutralResponse f 0 = 0 ∧ neutralResponse f 1 = 0 := by
  constructor
  · simp [neutralResponse, neutralKernel]
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with s hs
    simp [neutralKernel, hs,
      (neutralCollarGreen_dirichlet_values s ⟨hs.1.le, hs.2⟩).2]

theorem neutralResponse_at_continuous (f : RealRadialL2) (u : ℝ → ℝ)
    (hC : Continuous u) (hf : ∀ᵐ s ∂radialMeasure, f s = u s)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    neutralResponse f r = neutralGreenApplied u r := by
  rw [neutralGreenApplied_eq_integral u hC hr,
    intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [hf, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with s h₁ hs
  simp [neutralKernel, hs, hr.1, hr.2.le, h₁]

end UV.ExpandedNeutralRadial
