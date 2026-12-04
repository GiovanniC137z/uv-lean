import UV.ExpandedNormalWordIntegral
import Mathlib.MeasureTheory.Group.Measure

/-! Translation to the literal nonnegative block variables used in the
normal-word proof, with weights in `1 + y` and product Lebesgue measure. -/

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace UV.ExpandedNormalWord

variable {B E : Type*} [Fintype B] [Fintype E]

def nonnegativeBlockDomain : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Ici 0

def shiftedBlockKernel (d : B → ℝ) (src dst : E → B) (y : B → ℝ) : ℝ :=
  (∏ v, (1 + y v) ^ (d v - 1)) * ∏ e, min (1 + y (src e)) (1 + y (dst e))

omit [Fintype B] in
theorem blockDomain_preimage_add_one :
    (fun y : B → ℝ => y + fun _ => 1) ⁻¹' blockDomain = nonnegativeBlockDomain := by
  ext y
  simp only [Set.mem_preimage, mem_blockDomain, Pi.add_apply, nonnegativeBlockDomain,
    Set.mem_pi, Set.mem_univ, Set.mem_Ici, true_implies]
  constructor
  · intro h v
    linarith [h v]
  · intro h v
    linarith [h v]

theorem integrableOn_shiftedBlockKernel_iff
    (d : B → ℝ) (src dst : E → B) :
    IntegrableOn (shiftedBlockKernel d src dst) nonnegativeBlockDomain ↔
      IntegrableOn (blockKernel d src dst) blockDomain := by
  have he := measurePreserving_add_right (volume : Measure (B → ℝ)) (fun _ => 1)
  have hi := he.integrableOn_comp_preimage (Homeomorph.addRight (fun _ : B => (1 : ℝ))).measurableEmbedding
    (f := blockKernel d src dst) (s := blockDomain)
  rw [blockDomain_preimage_add_one] at hi
  have hfun : (blockKernel d src dst ∘ (fun y : B → ℝ => y + fun _ => 1)) =
      shiftedBlockKernel d src dst := by
    funext y
    simp [blockKernel, shiftedBlockKernel, Pi.add_apply, add_comm]
  rw [hfun] at hi
  exact hi

theorem integrableOn_shiftedBlockKernel_iff_subset_cost_negative [DecidableEq B]
    (d : B → ℝ) (src dst : E → B) :
    IntegrableOn (shiftedBlockKernel d src dst) nonnegativeBlockDomain ↔
      ∀ S : Finset B, S.Nonempty → subsetCost d src dst S < 0 := by
  rw [integrableOn_shiftedBlockKernel_iff, integrableOn_blockKernel_iff_subset_cost_negative]

/-- The continuous criterion in the exact shifted block variables of the
manuscript. Its measure is explicitly the product of one-dimensional
Lebesgue measures. -/
theorem shifted_block_integral_iff_internal_edge_count [DecidableEq B]
    (d : B → ℝ) (src dst : E → B) :
    IntegrableOn (fun y : B → ℝ =>
      (∏ v, (1 + y v) ^ (d v - 1)) * ∏ e, min (1 + y (src e)) (1 + y (dst e)))
      nonnegativeBlockDomain (Measure.pi fun _ : B => (volume : Measure ℝ)) ↔
      ∀ S : Finset B, S.Nonempty →
        (∑ v ∈ S, d v) +
          ((Finset.univ.filter fun e => src e ∈ S ∧ dst e ∈ S).card : ℝ) < 0 := by
  simpa only [shiftedBlockKernel, subsetCost_eq_sum_add_internal_edge_count, ←volume_pi] using
    (integrableOn_shiftedBlockKernel_iff_subset_cost_negative d src dst)

end UV.ExpandedNormalWord
