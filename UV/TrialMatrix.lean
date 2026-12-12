import UV.TrialDivided
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Entrywise evaluation on a diagonal spectral matrix. The
calculation retains an arbitrary matrix perturbation. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Matrix.Norms.Operator RealInnerProductSpace
namespace UV.SectorPlane.Trial

variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℂ}

omit [Fintype ι] in
theorem diag_shift (d : ι → ℂ) (z : ℂ) :
    z • (1:Matrix ι ι ℂ) - Matrix.diagonal d = Matrix.diagonal (fun i => z-d i) := by
  ext i j
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply,
    Matrix.diagonal_apply,smul_eq_mul]
  split <;> simp

theorem diag_regular (hd : ∀ i, d i ∈ ball c r) :
    regular c r (Matrix.diagonal d) := by
  intro z hz
  rw [diag_shift]
  refine ⟨⟨Matrix.diagonal (fun i => z-d i),Matrix.diagonal (fun i => (z-d i)⁻¹),?_,?_⟩,rfl⟩
  · rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,mul_inv_cancel₀ (sep (hd i) hz)]
    · simp [h]
  · rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,inv_mul_cancel₀ (sep (hd i) hz)]
    · simp [h]

theorem diag_res (hd : ∀ i, d i ∈ ball c r) {z : ℂ} (hz : z ∈ sphere c r) :
    res (Matrix.diagonal d) z = Matrix.diagonal (fun i => (z-d i)⁻¹) := by
  have hu := diag_regular hd z hz
  symm
  unfold res
  apply (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ hu).mpr _ |>.trans (one_mul _)
  rw [diag_shift,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,inv_mul_cancel₀ (sep (hd i) hz)]
  · simp [h]

def entry (i j : ι) : Matrix ι ι ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem diag_calc (hr : 0 ≤ r) (hd : ∀ i, d i ∈ ball c r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) :
    calcF c r f (Matrix.diagonal d) = Matrix.diagonal (fun i => f (d i)) := by
  have hc : ContinuousOn (fun z => f z • res (Matrix.diagonal d) z) (sphere c r) := by
    intro z hz
    exact ((hf z (sphere_subset_closedBall hz)).continuousAt.smul
      (fixed_res_cont (diag_regular hd z hz))).continuousWithinAt
  ext i j
  change entry i j (calcF c r f (Matrix.diagonal d)) = _
  rw [calcF,map_contour _ hr hc]
  have he : EqOn (fun z => entry i j (f z • res (Matrix.diagonal d) z))
      (fun z => (z-d i)⁻¹ * (if i=j then f z else 0)) (sphere c r) := by
    intro z hz
    change (f z • res (Matrix.diagonal d) z) i j = _
    rw [diag_res hd hz,Matrix.smul_apply,Matrix.diagonal_apply,smul_eq_mul]
    split <;> simp [mul_comm]
  rw [contour,circleIntegral.integral_congr hr he,Matrix.diagonal_apply]
  by_cases h : i=j
  · simp only [if_pos h]
    exact cauchy (hd i) hf
  · simp only [if_neg h]
    exact cauchy (f := fun _ => 0) (hd i) (fun _ _ => analyticAt_const)

theorem diag_first (hr : 0 ≤ r) (hd : ∀ i, d i ∈ ball c r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (X : Matrix ι ι ℂ) (i j : ι) :
    first c r f (Matrix.diagonal d) X i j = dslope f (d i) (d j) * X i j := by
  have hc : ContinuousOn (fun z => f z •
      (res (Matrix.diagonal d) z * X * res (Matrix.diagonal d) z)) (sphere c r) := by
    intro z hz
    have h := fixed_res_cont (diag_regular hd z hz)
    exact ((hf z (sphere_subset_closedBall hz)).continuousAt.smul
      ((h.mul continuousAt_const).mul h)).continuousWithinAt
  change entry i j (first c r f (Matrix.diagonal d) X) = _
  rw [first,map_contour _ hr hc]
  have he : EqOn (fun z => entry i j (f z •
      (res (Matrix.diagonal d) z * X * res (Matrix.diagonal d) z)))
      (fun z => X i j * (f z * ((z-d i)⁻¹*(z-d j)⁻¹))) (sphere c r) := by
    intro z hz
    change (f z • (res (Matrix.diagonal d) z * X * res (Matrix.diagonal d) z)) i j = _
    rw [diag_res hd hz,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,smul_eq_mul]
    ring
  rw [←divided (hd i) (hd j) hf,contour,contour,circleIntegral.integral_congr hr he,
    circleIntegral.integral_const_mul,smul_eq_mul,smul_eq_mul]
  ring

end UV.SectorPlane.Trial
