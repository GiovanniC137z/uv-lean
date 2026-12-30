import UV.AxialInverseTrace

/-! Resolvent ordering via a sum of Gram kernels. Keeping the boundary term is essential at zero angular momentum. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}


def wave (d r v : ℝ) := r^2*exp (-|d| * (collarDepth r-v))
def gap (d b r v : ℝ) := wave d r v-wave b r v
def diff (d b v r : ℝ) := phi d v r-phi b v r

theorem wave_deriv (d r v : ℝ) : HasDerivAt (wave d r) (|d| * wave d r v) v := by
  apply (((((hasDerivAt_id' v).const_sub (collarDepth r)).const_mul (-|d|)).exp).const_mul
    (r^2)).congr_deriv
  unfold wave
  ring

theorem gap_deriv (d b r s v : ℝ) :
    HasDerivAt (fun x => gap d b r x*gap d b s x)
      ((|b| + |d|)*(gap d b r v*gap d b s v)-
        (|b| - |d|)*(wave d r v*wave d s v-wave b r v*wave b s v)) v := by
  apply (((wave_deriv d r v).sub (wave_deriv b r v)).mul
     ((wave_deriv d s v).sub (wave_deriv b s v))).congr_deriv
  simp only [Pi.sub_apply,gap]
  ring

theorem gap_integral (d b : ℝ) (hr : r∈J) (hs : s∈J) :
    (∫ v in Ioc 0 (min (collarDepth r) (collarDepth s)),
      (|b| + |d|)*(gap d b r v*gap d b s v)-
        (|b| - |d|)*(wave d r v*wave d s v-wave b r v*wave b s v)) =
      -(gap d b r 0*gap d b s 0) := by
  have h := le_min (depth_pos hr) (depth_pos hs)
  rw [←intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => gap_deriv d b r s v)
      (Continuous.intervalIntegrable (by unfold gap wave;fun_prop) _ _)]
  rcases le_total (collarDepth r) (collarDepth s) with e|e
  · rw [min_eq_left e]
    simp [gap,wave]
  rw [min_eq_right e]
  simp [gap,wave]

theorem diff_product (d b r s : ℝ) :
    (fun v => diff d b v r*diff d b v s) =
    (Ioc 0 (min (collarDepth r) (collarDepth s))).indicator
      (fun v => gap d b r v*gap d b s v) := by
  funext v
  by_cases h : v∈Ioc 0 (min (collarDepth r) (collarDepth s))
  · obtain ⟨a,b'⟩ := le_min_iff.mp h.2
    simp only [indicator_of_mem h,diff,phi,if_pos (show v ∈ Ioc 0 (collarDepth r) from
      ⟨h.1,a⟩),if_pos (show v ∈ Ioc 0 (collarDepth s) from ⟨h.1,b'⟩),gap,wave]
  rw [indicator_of_notMem h]
  by_cases hv : v∈Ioc 0 (collarDepth r)
  · have hw : v∉Ioc 0 (collarDepth s) := fun hw => h ⟨hv.1,le_min hv.2 hw.2⟩
    simp only [diff,phi,if_neg hw,sub_zero,mul_zero]
  simp only [diff,phi,if_neg hv,sub_zero,zero_mul]

theorem diff_int (d b r s : ℝ) : Integrable (fun v => diff d b v r*diff d b v s) := by
  rw [diff_product]
  exact (ContinuousOn.integrableOn_Icc (by unfold gap wave;fun_prop) |>.mono_set
    Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc

end UV.AxialGreen
