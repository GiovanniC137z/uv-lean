import UV.CriticalWilsonLogRoot
import UV.CriticalWilsonLogHessian

/-! Derivative of the unrestricted trace deficit on the real skew axis. The second variation controls the first without a choice of singular vectors depending on charge. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


theorem skew_zero : Skew (0 : HSKernel I) := by simp [Skew]

variable [DecidableEq I] {a b : HSKernel I}

theorem Skew.along (h : Skew a) (k : Skew b) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Q (a+s • b)) (fderiv ℝ Q (a+t • b) b) t ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ Q (a+s • b) b) (quadratic (a+t • b) b) t := by
  have d : HasDerivAt (fun s : ℝ => a+s • b) b t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const b).const_add a
  refine ⟨?_,?_⟩
  · exact (h.line k t).differentiable.hasFDerivAt.comp_hasDerivAt_of_eq t d rfl
  simpa only [map_zero,add_zero] using motion (f:=fun s : ℝ => a+s • b)
    (u:=fun _ => b) (h.line k) (fun _ => k) d (hasDerivAt_const t b) skew_zero

theorem Skew.bound (h : Skew a) (k : Skew b) :
    |fderiv ℝ Q a b| ≤ 2*√2*√(Q a)*‖b‖ := by
  by_cases z : b = 0
  · simp [z]
  have p := norm_pos_iff.mpr z
  have r := square_root p
    (u:=fun t : ℝ => Q (a+t • b))
    (v:=fun t : ℝ => fderiv ℝ Q (a+t • b) b)
    (w:=fun t : ℝ => quadratic (a+t • b) b)
    (fun t => (h.along k t).1) (fun t => (h.along k t).2)
    (fun t => ((h.line k t).quadratic_range _).2) (fun _ => Q_nn _)
  simpa only [zero_smul,add_zero] using r

theorem Skew.trace_estimate (h : Skew a) (k : Skew b) :
    Summable (diagonal a b) ∧
    |fderiv ℝ Q a b| = 2*|(∑' j, diagonal a b j).re| ∧
    |fderiv ℝ Q a b| ≤ 2*√2*√(Q a)*‖b‖ := by
  refine ⟨(h.trace b).summable,?_,h.bound k⟩
  rw [h.trace_derivative k,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]


end UV.CriticalWilson.LogDeficit
