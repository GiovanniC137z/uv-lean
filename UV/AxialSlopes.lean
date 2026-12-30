import UV.AxialCusp

/-! One-sided derivatives and the exact condition for twice differentiable dependence at an integer holonomy. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.HolonomyBoundary

open UV.RoughCurvature UV.ExpandedNormalWord UV.AbsoluteContinuity
variable {b r t a : ℝ} {v : ℝ → ℝ}

variable {g : ℤ → ℂ}

theorem line (g : ℤ → ℂ) (k : ℤ) (m : ℝ) :
    HasDerivAt (fun a : ℝ => total k g + m*(a-k)) m k := by
  simpa using (((hasDerivAt_id' (k:ℝ)).sub_const (k:ℝ)).const_mul m).const_add (total k g)

theorem cusp_near (k : ℤ) : ∀ᶠ a : ℝ in 𝓝 (k:ℝ),|a-k|<1 :=
  (show Continuous (fun a : ℝ => |a-k|) by fun_prop).continuousAt.eventually
    (gt_mem_nhds (by simp))

theorem one_sided (hg : halfSpace g) (k : ℤ) :
    HasDerivWithinAt (fun a => total a g) (tilt k g+‖g k‖^2) (Ioi k) k ∧
    HasDerivWithinAt (fun a => total a g) (tilt k g-‖g k‖^2) (Iio k) k := by
  constructor
  · apply (line g k _).hasDerivWithinAt.congr_of_eventuallyEq _ (by simp)
    filter_upwards [self_mem_nhdsWithin, (cusp_near k).filter_mono nhdsWithin_le_nhds] with a ha h
    rw [boundary_cusp hg k h,abs_of_pos (sub_pos.mpr (mem_Ioi.mp ha))]
    ring
  apply (line g k _).hasDerivWithinAt.congr_of_eventuallyEq _ (by simp)
  filter_upwards [self_mem_nhdsWithin, (cusp_near k).filter_mono nhdsWithin_le_nhds] with a ha h
  rw [boundary_cusp hg k h,abs_of_neg (sub_neg.mpr (mem_Iio.mp ha))]
  ring

theorem differentiable_iff (hg : halfSpace g) (k : ℤ) :
    DifferentiableAt ℝ (fun a => total a g) (k:ℝ) ↔ g k=0 := by
  constructor
  · intro hd
    obtain ⟨hr,hl⟩ := one_sided hg k
    have er := (hr.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))
    have el := (hl.derivWithin (uniqueDiffWithinAt_Iio _)).symm.trans
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  intro hz
  apply (line g k (tilt k g)).differentiableAt.congr_of_eventuallyEq
  filter_upwards [cusp_near k] with a ha
  rw [boundary_cusp hg k ha,hz]
  simp

theorem twice_iff (hg : halfSpace g) (k : ℤ) :
    ContDiffAt ℝ 2 (fun a => total a g) (k:ℝ) ↔ g k=0 := by
  constructor
  · intro h
    exact (differentiable_iff hg k).mp (h.differentiableAt (by norm_num))
  intro h
  have hc : ContDiffAt ℝ 2 (fun a : ℝ => total k g + tilt k g*(a-k)) (k:ℝ) := by fun_prop
  apply hc.congr_of_eventuallyEq
  filter_upwards [cusp_near k] with a ha
  rw [boundary_cusp hg k ha,h]
  simp

end UV.HolonomyBoundary
