import UV.RayLift

/-! An isometry along each fixed unit direction. The scalar value is attained by the collinear route in every such direction. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


def along (x : E) (t : V) : K := WithLp.toLp 2 (fun p => x p.1*t p.2)

theorem along_norm (x : E) {t : V} (ht : ‖t‖=1) : ‖along x t‖=‖x‖ := by
  rw [← size_norm]
  have hr (j) : row (along x t) j=x j • t := rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq x]
  simp [size,hr,norm_smul,ht]

omit [Fintype ι] in
theorem along_routed (C : Matrix ι (Fin L) ℝ) (x : E) (t : V) (i : ι) :
    residualRouting C i (along x t) = rows C i x • t := by
  ext m
  rw [residualRouting_component]
  change (∑ j, C i j*(x j*t m))=(∑ j, C i j*x j)*t m
  simp [Finset.sum_mul,mul_assoc]

theorem along_score (C : Matrix ι (Fin L) ℝ) (h : ι → ℝ) (x : E)
    {t : V} (ht : ‖t‖=1) : score C h (along x t)=g (rows C) h x := by
  simp only [score,g,along_routed,norm_smul,ht,mul_one,Real.norm_eq_abs]

end UV.RayMargin
