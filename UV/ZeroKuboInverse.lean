import UV.ZeroKuboPrimitive

/-! Quantile map for two positive densities. Work only in the open
range of the cumulative integral, where its inverse is differentiable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open Function
variable {f g : ℝ → ℝ}

theorem inverse_step (h : Density f) {x : ℝ} (hx : x∈Ioo 0 (∫ t,f t)) :
    HasDerivAt (invFun (prim f)) (f (invFun (prim f) x))⁻¹ x := by
  have he : ∀ᶠ y in 𝓝 x,prim f (invFun (prim f) y)=y :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)).mono fun _ hy => invFun_eq (onto h hy)
  have hc : ContinuousAt (invFun (prim f)) x := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have ha' := prim_strict h ha
      rw [he.self_of_nhds] at ha'
      filter_upwards [he,eventually_gt_nhds ha'] with y hy hy'
      apply (prim_strict h).lt_iff_lt.mp
      rwa [hy]
    · intro a ha
      have ha' := prim_strict h ha
      rw [he.self_of_nhds] at ha'
      filter_upwards [he,eventually_lt_nhds ha'] with y hy hy'
      apply (prim_strict h).lt_iff_lt.mp
      rwa [hy]
  exact HasDerivAt.of_local_left_inverse hc (prim_step h _) (h.pos _).ne' he

def ratio (f g : ℝ → ℝ) := (∫ x,g x)/(∫ x,f x)
def push (f g : ℝ → ℝ) (x : ℝ) := invFun (prim g) (ratio f g*prim f x)

theorem ratio_pos (hf : Density f) (hg : Density g) : 0<ratio f g :=
  div_pos (total_pos hg) (total_pos hf)

theorem ratio_id (hf : Density f) (g : ℝ → ℝ) :
    ratio f g*(∫ x,f x)=(∫ x,g x) := div_mul_cancel₀ _ (total_pos hf).ne'

theorem push_step (hf : Density f) (hg : Density g) (x : ℝ) :
    HasDerivAt (push f g) (ratio f g*f x/g (push f g x)) x := by
  have hp := ratio_pos hf hg
  have hy : ratio f g * prim f x ∈ Ioo 0 (∫ t,g t) :=
    ⟨mul_pos hp (prim_range hf x).1,(mul_lt_mul_of_pos_left
      (prim_range hf x).2 hp).trans_eq (ratio_id hf g)⟩
  have hd := (inverse_step hg hy).comp x ((prim_step hf x).const_mul (ratio f g))
  rw [div_eq_mul_inv,mul_comm]
  exact hd

end UV.SlabPhoton
