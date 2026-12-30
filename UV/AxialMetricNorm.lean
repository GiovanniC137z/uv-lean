import UV.AxialBoundary
import UV.AxialClosure

/-! The minimizing family has finite norm for the actual metric volume, even when an integer holonomy leaves a constant mode. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.HolonomyBoundary

open UV.RoughCurvature UV.ExpandedNormalWord UV.AbsoluteContinuity
variable {b r t a : ℝ} {v : ℝ → ℝ}

variable {g : ℤ → ℂ}

def metric (w : Family) := ∑' j,∫⁻ r in Ioo (0:ℝ) 1,
  ENNReal.ofReal (r^4*‖w j (collarDepth r)‖^2)

theorem size (hb : 0≤b) (x : ℂ) {z : ℝ} (hz : 0<z) :
    ‖solution b x z‖ ≤ ‖x‖ := by
  rw [solution,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hz.le))

theorem finite_metric (hg : halfSpace g) (a : ℝ) : metric (minimizer a g)<⊤ := by
  have h : metric (minimizer a g) ≤ ∑' j,ENNReal.ofReal (‖g j‖^2) := by
    apply ENNReal.tsum_le_tsum
    intro j
    calc
      _ ≤ ∫⁻ _r in Ioo (0:ℝ) 1, ENNReal.ofReal (‖g j‖^2) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro r hr
        exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ hr.1.le hr.2.le)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (size (abs_nonneg ((j:ℝ)-a)) (g j)
            (collarDepth_in_positive_halfline hr)) 2))
      _ = _ := by simp [volume_Ioo]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg ‖g j‖) (data_mass hg)] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

theorem energy_minimum (hg : halfSpace g) (a : ℝ) :
    IsLeast {x | ∃ w, fit a g w ∧ metric w < ⊤ ∧ x=pay a w}
      (ENNReal.ofReal (∑' j : ℤ, |(j:ℝ)-a| * ‖g j‖^2)) := by
  obtain ⟨h,h₀,h₁⟩ := minimum_all hg a
  refine ⟨⟨minimizer a g,h,finite_metric hg a,h₀.symm⟩,?_⟩
  rintro x ⟨w,hw,_,rfl⟩
  exact h₁ w hw

end UV.HolonomyBoundary
