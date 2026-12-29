import UV.HeatLinkContactBook

/-! An explicit quadratic remainder on real lines and its stability under simultaneous pointwise limits of the values and slope at one point. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type} {l : Filter I} [l.NeBot]

theorem taylor {f g h : ℝ → E} {C : ℝ} (hc : 0 ≤ C)
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x)
    (b : ∀ x, ‖h x‖ ≤ C) (x a : ℝ) :
    ‖f (x+a)-f x-a • g x‖ ≤ C*‖a‖^2 := by
  have q (z : ℝ) : ‖g z - g x‖ ≤ C * ‖z - x‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (dg t).hasDerivWithinAt) (fun t _ => b t) (mem_univ x) (mem_univ z)
  let u (z : ℝ) := f z - f x - (z-x) • g x
  have d (z : ℝ) : HasDerivAt u (g z - g x) z := by
    simpa only [u,one_smul] using
      ((df z).sub_const (f x)).sub (((hasDerivAt_id' z).sub_const x).smul_const (g x))
  have z : x+a ∈ Metric.closedBall x ‖a‖ := by simp [Metric.mem_closedBall,dist_eq_norm]
  have j := (convex_closedBall x ‖a‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (d t).hasDerivWithinAt)
    (fun t ht => (q t).trans (mul_le_mul_of_nonneg_left (show ‖t-x‖ ≤ ‖a‖ by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using ht) hc))
    (Metric.mem_closedBall_self (norm_nonneg _)) z
  simpa [u,pow_two,mul_assoc] using j

theorem limit_slope {f : ℝ → E} {u : I → ℝ → E} {v : I → E} {d : E} {x C : ℝ}
    (b : ∀ i a, ‖u i (x+a) - u i x - a • v i‖ ≤ C*‖a‖^2)
    (p : ∀ z, Tendsto (fun i => u i z) l (𝓝 (f z))) (q : Tendsto v l (𝓝 d)) :
    HasDerivAt f d x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsBigO.trans_isLittleO _ (Asymptotics.isLittleO_pow_id (by decide : 1<2))
  refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun a => ?_)
  have h := le_of_tendsto' (((p (x+a)).sub (p x)).sub (q.const_smul a)).norm (fun i => b i a)
  simpa [norm_pow] using h


end UV.SlabPhoton.Contact
