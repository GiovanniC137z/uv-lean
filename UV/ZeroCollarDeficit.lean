import UV.ZeroCollarModes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A one-dimensional deficit estimate for a singular barrier. The split at the critical radius controls the shrinking tip without a cut in the operator. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {z : ℝ}

theorem inv_square (hz : 0<z) (hz' : z≤1) :
    IntervalIntegrable (fun r => (z/r)^2) volume z 1 ∧
    (∫ r in z..1,(z/r)^2)≤z := by
  have hc : ContinuousOn (fun r => (z/r)^2) (Icc z 1) :=
    (continuousOn_const.div continuousOn_id (fun _ h => (hz.trans_le h.1).ne')).pow _
  have hi := hc.intervalIntegrable_of_Icc hz' (μ:=volume)
  have hd (r : ℝ) (hr : r∈Ioo z 1) : HasDerivAt (fun y => -(z^2)/y) ((z/r)^2) r := by
    have hp := hz.trans hr.1
    convert (hasDerivAt_const r (-(z^2))).div (hasDerivAt_id' r) hp.ne' using 1
    rw [div_pow]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz'
    (continuousOn_const.div continuousOn_id (fun _ h => (hz.trans_le h.1).ne')) hd hi
  refine ⟨hi,he.trans_le ?_⟩
  change -(z^2)/1- (-(z^2)/z) ≤ z
  rw [div_one,show -(z^2)/z= -z by field_simp]
  linarith [sq_nonneg z]

theorem barrier_loss {f : ℝ → ℝ} (hz : 0<z)
    (hi : IntervalIntegrable f volume 0 1)
    (hf : ∀ r∈Ioo (0:ℝ) 1,f r≤1) (hg : ∀ r∈Ioo z 1,f r≤(z/r)^2) :
    (∫ r in (0:ℝ)..1,f r)≤2*z := by
  have hm {a : ℝ} (ha : 0≤a) (h₁ : a≤1) (h : IntervalIntegrable f volume 0 a) :
      (∫ r in (0:ℝ)..a,f r)≤a := by
    apply (intervalIntegral.integral_mono_on_of_le_Ioo ha h
      (intervalIntegrable_const (c:=(1:ℝ))) (fun r hr => hf r ⟨hr.1,hr.2.trans_le h₁⟩)).trans_eq
    simp
  rcases le_total 1 z with h|h
  · exact (hm zero_le_one le_rfl hi).trans (by linarith)
  have hl : IntervalIntegrable f volume 0 z := by
    apply hi.mono_set
    rw [uIcc_of_le hz.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl h
  have hr : IntervalIntegrable f volume z 1 := by
    apply hi.mono_set
    rw [uIcc_of_le h,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hz.le le_rfl
  obtain ⟨hi',hu⟩ := inv_square hz h
  rw [←intervalIntegral.integral_add_adjacent_intervals hl hr,two_mul]
  exact add_le_add (hm hz.le h hl)
    ((intervalIntegral.integral_mono_on_of_le_Ioo h hr hi' hg).trans hu)

theorem exp_defect (x : ℝ) : 1-exp (-x)≤x := by linarith [Real.add_one_le_exp (-x)]

end UV.QuarticTrace