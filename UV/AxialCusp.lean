import UV.AxialBoundary

/-! All sectors except the resonant one are exactly affine on a common neighborhood. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.HolonomyBoundary

open UV.RoughCurvature UV.ExpandedNormalWord UV.AbsoluteContinuity
variable {b r t a : ℝ} {v : ℝ → ℝ}

variable {g : ℤ → ℂ}
def skew (k : ℤ) (g : ℤ → ℂ) (j : ℤ) :=
  (if j<k then (1:ℝ) else if k<j then -1 else 0)*‖g j‖^2
def tilt (k : ℤ) (g : ℤ → ℂ) := ∑' j,skew k g j

theorem skew_summable (hg : halfSpace g) (k : ℤ) : Summable (skew k g) := by
  apply Summable.of_norm_bounded (data_mass hg)
  intro j
  unfold skew
  split_ifs <;> simp

theorem one_cusp (g : ℤ → ℂ) (k j : ℤ) (ha : |a-k|<1) :
    fee a g j = fee k g j + skew k g j*(a-k) + if j=k then ‖g k‖^2*|a-k| else 0 := by
  unfold fee weight skew
  rw [abs_lt] at ha
  rcases lt_trichotomy j k with h|h|h
  · have hj : (j:ℝ)+1≤k := by exact_mod_cast (show j+1≤k by omega)
    rw [if_neg h.ne,if_pos h,abs_of_neg (by linarith [ha.1] : (j:ℝ)-a<0),
      abs_of_neg (by linarith : (j:ℝ)-k<0)]
    ring
  · subst j
    rw [if_pos rfl,if_neg (lt_irrefl k),if_neg (lt_irrefl k),abs_sub_comm]
    simp [mul_comm]
  have hj : (k:ℝ)+1≤j := by exact_mod_cast (show k+1≤j by omega)
  rw [if_neg h.ne',if_neg h.not_gt,if_pos h,abs_of_pos (by linarith [ha.2] : 0<(j:ℝ)-a),
    abs_of_pos (by linarith : 0<(j:ℝ)-k)]
  ring

theorem boundary_cusp (hg : halfSpace g) (k : ℤ) (ha : |a-k|<1) :
    total a g = total k g + tilt k g*(a-k) + ‖g k‖^2*|a-k| := by
  have h : Summable (fun j : ℤ => if j=k then ‖g k‖^2*|a-k| else (0:ℝ)) :=
    summable_of_ne_finset_zero (s:={k}) fun j hj => if_neg (by simpa using hj)
  unfold total tilt
  simp_rw [fun j => one_cusp g k j ha]
  have hs := (skew_summable hg k).mul_right (a-k)
  rw [((cost_summable hg k).add hs).tsum_add h,(cost_summable hg k).tsum_add hs,
    tsum_mul_right,tsum_ite_eq]

end UV.HolonomyBoundary
