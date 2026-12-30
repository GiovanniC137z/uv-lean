import UV.AxialGreenKernel

/-! A Gram integral for the exact inverse kernel at both zero and nonzero real frequencies. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

def phi (d v r : ℝ) :=
  if v∈Ioc 0 (collarDepth r) then r^2*exp (-|d| * (collarDepth r-v)) else 0

def strip (d z w v : ℝ) := exp (-|d| * (z+w-2*v))

theorem strip_int (d : ℝ) (hz : 0≤z) (hw : 0≤w) :
    (∫ v in Ioc 0 (min z w),strip d z w v) = profile d z w := by
  have hm := le_min hz hw
  rw [←intervalIntegral.integral_of_le hm,profile]
  split
  next hd =>
    simp [hd,strip]
  next hd =>
    have hb := abs_pos.mpr hd
    let f := fun v => strip d z w v / (2 * |d|)
    have he (v) : HasDerivAt f (strip d z w v) v := by
      have h := (((((hasDerivAt_id' v).const_mul 2).const_sub
        (z+w)).const_mul (-|d|)).exp).div_const (2 * |d|)
      apply h.congr_deriv
      unfold strip
      field_simp
    have hi : Continuous (strip d z w) := by unfold strip;fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => he v) (hi.intervalIntegrable _ _)]
    have hmin : z+w-2*min z w = |z-w| := by
      rcases le_total z w with h|h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
      rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
    dsimp only [f,strip]
    rw [hmin,mul_zero,sub_zero,sub_div]

theorem phi_nn (d v r : ℝ) : 0≤phi d v r := by
  unfold phi
  split <;> positivity

theorem phi_le (d v : ℝ) (hr : r∈J) : phi d v r ≤ 1 := by
  unfold phi
  split
  next h =>
    exact mul_le_one₀ (pow_le_one₀ hr.1.le hr.2) (exp_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _))
        (sub_nonneg.mpr h.2)))
  exact zero_le_one

theorem phi_prod (d r s : ℝ) :
    (fun v => phi d v r*phi d v s) =
    (Ioc 0 (min (collarDepth r) (collarDepth s))).indicator
      (fun v => r^2*s^2*strip d (collarDepth r) (collarDepth s) v) := by
  funext v
  by_cases h : v∈Ioc 0 (min (collarDepth r) (collarDepth s))
  · obtain ⟨a,b⟩ := le_min_iff.mp h.2
    rw [indicator_of_mem h,phi,phi,if_pos ⟨h.1,a⟩,if_pos ⟨h.1,b⟩,strip,
      mul_mul_mul_comm,←exp_add]
    ring_nf
  rw [indicator_of_notMem h,phi,phi]
  split_ifs with h₁ h₂ <;> try simp only [zero_mul,mul_zero]
  exact (h ⟨h₁.1,le_min h₁.2 h₂.2⟩).elim

theorem gram (d : ℝ) (hr : r∈J) (hs : s∈J) :
    (∫ v,phi d v r*phi d v s) = K d r s := by
  rw [phi_prod,integral_indicator measurableSet_Ioc,integral_const_mul,
    strip_int _ (depth_pos hr) (depth_pos hs),K]

theorem gram_int (d r s : ℝ) : Integrable (fun v => phi d v r*phi d v s) := by
  rw [phi_prod]
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact (show Continuous (fun v => r^2*s^2*strip d (collarDepth r) (collarDepth s) v)
    by unfold strip;fun_prop).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

end UV.AxialGreen
