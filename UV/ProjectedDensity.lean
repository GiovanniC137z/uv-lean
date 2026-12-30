import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Two separated density insertions in the scalar Grassmann loop.
Only the marked source slots are compressed; the propagating state
space need not be finite. Arbitrary diagonal values drop out. -/
noncomputable section
namespace UV.ProjectedDensity
open Matrix Filter Real
open scoped Matrix Topology

/-- Kernel between two rank-one probes.  Keep both directed arcs. -/
def compressed (A B C D u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + diagonal ![u,v] * !![A,C;D,B]

theorem connected (A B C D : ℝ) :
    HasDerivAt (fun u => deriv (fun v => log (compressed A B C D u v).det) 0) (-C*D) 0 := by
  have h (u v : ℝ) : (compressed A B C D u v).det =
      (1+u*A)+v*((1+u*A)*B-u*C*D) := by
    simp [compressed,det_fin_two]
    ring
  simp_rw [h]
  have hv : ∀ᶠ u in 𝓝 (0:ℝ), 1+u*A ≠ 0 :=
    (show ContinuousAt (fun u : ℝ => 1+u*A) 0 by fun_prop).eventually_ne (by simp)
  have hu := ((hasDerivAt_id' (0:ℝ)).mul_const A).const_add 1
  have hd := (((hu.mul_const B).sub (((hasDerivAt_id' (0:ℝ)).mul_const C).mul_const D))).div
    hu (by simp)
  have he : HasDerivAt (fun u => ((1+u*A)*B-u*C*D)/(1+u*A)) (-C*D) 0 := by
    convert hd using 1
    simp
    ring
  apply he.congr_of_eventuallyEq
  filter_upwards [hv] with u h0
  have hk := ((((hasDerivAt_id' (0:ℝ)).mul_const ((1+u*A)*B-u*C*D)).const_add (1+u*A))).log
    (by simpa using h0)
  simpa using hk.deriv

theorem two_marks {X : Type*} [AddGroup X] (F : X → ℝ) (x y : X) (A B : ℝ) :
    deriv (fun u => deriv (fun v =>
      log (compressed A B (F (x-y)) (F (y-x)) u v).det) 0) 0 = -F (x-y)*F (y-x) :=
  (connected _ _ _ _).deriv

/-- Independent check from the cyclic second-order logarithm
−tr(M²)/2. Each rank-one close takes the indicated matrix element. -/
theorem cyclic {H : Type*} [AddCommGroup H] [Module ℝ H]
    (u v : H) (x y : H →ₗ[ℝ] ℝ) :
    -(x (y u • v) + y (x v • u))/2 = -x v * y u := by
  simp only [map_smul,smul_eq_mul]
  ring

end UV.ProjectedDensity
