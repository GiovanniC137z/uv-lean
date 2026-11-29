import UV.MatrixPencilCount
import UV.PoleCertificates

/-! A finite mesh on a circle certifies the inverse margin for a finite
pencil. Node lower bounds use the variational meaning of the smallest
singular value and the derivative bound applies to the entire arc. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace UV.PoleMesh

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]

private theorem bounded_inverse (A : H →L[ℂ] H) {d : ℝ} (hd : 0 < d)
    (h : ∀ v, d*‖v‖ ≤ ‖A v‖) : IsUnit A ∧ ‖Ring.inverse A‖ ≤ d⁻¹ := by
  have hinj : Function.Injective A := by
    intro v w he
    have hzero := h (v-w)
    rw [map_sub,he,sub_self,norm_zero] at hzero
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by by_contra! hp; exact (not_lt_of_ge hzero (mul_pos hd hp))) (norm_nonneg _)))
  have hu := ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj,A.toLinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨hu,(Ring.inverse A).opNorm_le_bound (inv_nonneg.mpr hd.le) ?_⟩
  intro v
  have hz := h ((Ring.inverse A) v)
  change d*‖(Ring.inverse A) v‖ ≤ ‖(A * Ring.inverse A) v‖ at hz
  rw [Ring.mul_inverse_cancel A hu,ContinuousLinearMap.one_apply] at hz
  rwa [←div_eq_inv_mul,le_div_iff₀ hd,mul_comm]

omit [FiniteDimensional ℂ H] in
private theorem arc_bound (Y : ℂ → H →L[ℂ] H) (c : ℂ) {R L : ℝ} (hR : 0 < R)
    (diff : ∀ z ∈ sphere c R, DifferentiableAt ℂ Y z)
    (hd : ∀ z ∈ sphere c R, ‖deriv Y z‖ ≤ L) (s t : ℝ) :
    ‖Y (circleMap c R s)-Y (circleMap c R t)‖ ≤ L*(R*|s-t|) := by
  let f := Y ∘ circleMap c R
  have hf (u : ℝ) := ((diff _ (circleMap_mem_sphere c hR.le u)).hasDerivAt).scomp u (hasDerivAt_circleMap c R u)
  have hb (u : ℝ) : ‖deriv f u‖ ≤ L*R := by
    rw [(hf u).deriv,norm_smul,norm_mul,norm_circleMap_zero,abs_of_pos hR,Complex.norm_I,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_right (hd _ (circleMap_mem_sphere c hR.le u)) hR.le
  have hg := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hf u).differentiableAt) (fun u _ => hb u) (mem_univ t) (mem_univ s)
  simpa only [f,Function.comp_apply,Real.norm_eq_abs,mul_assoc] using hg

/-- The node witnessing the circular arc can be lifted to any angle
representing that node, including across the 2π seam. The result supplies
the uniform inverse norm and the boundary perturbation ratio. -/
theorem circle_margin {ι : Type*} [Fintype ι] [Nonempty ι]
    (Y X : ℂ → H →L[ℂ] H) (c : ℂ) (R h L E : ℝ) (hR : 0 < R) (hL : 0 ≤ L)
    (node : ι → ℂ) (σ : ι → ℝ)
    (diff : ∀ z ∈ sphere c R, DifferentiableAt ℂ Y z)
    (hd : ∀ z ∈ sphere c R, ‖deriv Y z‖ ≤ L)
    (cover : ∀ t : ℝ, ∃ j s, circleMap c R s = node j ∧ R*|t-s| ≤ h)
    (sample : ∀ j v, σ j*‖v‖ ≤ ‖Y (node j) v‖)
    (perturb : ∀ z ∈ sphere c R, ‖X z-Y z‖ ≤ E) (hE : 0 ≤ E) :
    let d := Finset.univ.inf' Finset.univ_nonempty σ - L*h
    E < d → ∀ z ∈ sphere c R, IsUnit (Y z) ∧ ‖Ring.inverse (Y z)‖ ≤ d⁻¹ ∧
      ‖Ring.inverse (Y z)‖*‖X z-Y z‖ ≤ E/d ∧ E/d < 1 := by
  intro d hmargin z hz
  have hdz := hE.trans_lt hmargin
  have mem : z ∈ range (circleMap c R) := by rwa [range_circleMap,abs_of_pos hR]
  obtain ⟨t,rfl⟩ := mem
  obtain ⟨j,s,hnode,hgap⟩ := cover t
  have delta := (arc_bound Y c hR diff hd t s).trans (mul_le_mul_of_nonneg_left hgap hL)
  rw [hnode,norm_sub_rev] at delta
  have low (v : H) : d*‖v‖ ≤ ‖Y (circleMap c R t) v‖ := by
    have op := (Y (node j)-Y (circleMap c R t)).le_opNorm v
    rw [ContinuousLinearMap.sub_apply] at op
    have hdiff := (norm_sub_norm_le _ _).trans (op.trans (mul_le_mul_of_nonneg_right delta (norm_nonneg _)))
    have hs := sample j v
    have hj := mul_le_mul_of_nonneg_right (Finset.inf'_le σ (Finset.mem_univ j)) (norm_nonneg v)
    dsimp only [d]
    linarith only [hdiff,hs,hj]
  obtain ⟨hu,hi⟩ := bounded_inverse _ hdz low
  exact ⟨hu,hi,(mul_le_mul hi (perturb _ hz) (norm_nonneg _) (inv_nonneg.mpr hdz.le)).trans_eq
    (by ring), (div_lt_one hdz).mpr hmargin⟩

end UV.PoleMesh
