import UV.RaySphere

/-! Project every routed four-vector against the same marked unit direction. The routing and projection commute on the nose. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


def rows (C : Matrix ι (Fin L) ℝ) (i : ι) : E →ₗ[ℝ] ℝ where
  toFun x := ∑ j,C i j*x j
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' s x := by simp [Finset.mul_sum,mul_left_comm]

def row (k : K) (j : Fin L) : V := WithLp.toLp 2 (fun m => k (j,m))
def project (k : K) (t : Sphere) : E := WithLp.toLp 2 (fun j => ⟪row k j,t.val⟫)
def size (k : K) : E := WithLp.toLp 2 (fun j => ‖row k j‖)
def magnitudes (k : K) (t : Sphere) : E := WithLp.toLp 2 (fun j => |⟪row k j,t.val⟫|)

theorem size_norm (k : K) : ‖size k‖=‖k‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq k,Fintype.sum_prod_type]
  simp [size,EuclideanSpace.norm_sq_eq,row]

theorem magnitudes_norm (k : K) (t : Sphere) : ‖magnitudes k t‖=‖project k t‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq,project,magnitudes]

omit [Fintype ι] in
theorem projected (C : Matrix ι (Fin L) ℝ) (i : ι) (k : K) (t : Sphere) :
    rows C i (project k t) = ⟪residualRouting C i k,t.val⟫ := by
  change (∑ j,C i j*⟪row k j,t.val⟫)=_
  simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,star_trivial,residualRouting_component,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show row k j i=k (j,i) from rfl]
  ring

theorem continuous_projection (k : K) : Continuous (project k) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_const.inner continuous_subtype_val)

theorem continuous_magnitudes (k : K) : Continuous (magnitudes k) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => (continuous_const.inner continuous_subtype_val).abs)

end UV.RayMargin
