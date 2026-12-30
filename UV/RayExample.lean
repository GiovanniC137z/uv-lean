import UV.RayMinimum

/-! Two-loop separation from the positive-basis certificate. The exact answer is one quarter. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


open UV.FurtherResidual
open scoped Matrix

def exampleC : Matrix (Fin 3) (Fin 2) ℝ := !![1,0;0,1;1,1]
def exampleH : Fin 3 → ℝ := ![1,1,-3/4]

theorem example_scalar (x : EuclideanSpace ℝ (Fin 2)) :
    g (rows exampleC) exampleH x=|x 0|+|x 1| -3/4*|x 0+x 1| := by
  simp [g,exampleH,exampleC,rows,Fin.sum_univ_succ]
  ring

theorem example_bound (x : EuclideanSpace ℝ (Fin 2)) :
    (1/4:ℝ)*‖x‖≤g (rows exampleC) exampleH x := by
  have hb : ‖x‖≤|x 0|+|x 1| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,add_sq]
    nlinarith [abs_nonneg (x 0),abs_nonneg (x 1)]
  rw [example_scalar]
  linarith [abs_add_le (x 0) (x 1)]

theorem example_margin : linearMargin exampleC exampleH=1/4 ∧
    (1-3*Real.sqrt 2/4:ℝ)<0 := by
  constructor
  · apply IsLeast.csInf_eq
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hv : ‖v‖=1 := by simp [v]
    refine ⟨⟨along v (e 0),mem_sphere_zero_iff_norm.mpr ((along_norm v (e_unit 0)).trans hv),?_⟩,?_⟩
    · change score exampleC exampleH (along v (e 0))=1/4
      rw [along_score _ _ _ (e_unit 0),example_scalar]
      norm_num [v,EuclideanSpace.single_apply]
    rintro _ ⟨k,hk,rfl⟩
    simpa only [mem_sphere_zero_iff_norm.mp hk,mul_one] using
      (lift exampleC exampleH k (by norm_num) example_bound).2.2
  · nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 from by norm_num),Real.sqrt_nonneg 2]

end UV.RayMargin
