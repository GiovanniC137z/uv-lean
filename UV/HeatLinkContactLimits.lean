import UV.HeatLinkContactCluster

/-! Pass arbitrary mixed directional estimates to pointwise limits, spending one extra derivative and no derivative of the majorant. -/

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
variable [ProperSpace E] {b : Frame} {r P : Connection b → ℝ} {M : ℝ}
  {n : ℕ} {f : Connection b → E} {u : I → Connection b → E} {Q : I → Connection b → ℝ}

theorem limit_step (nr : ∀ B, 0 ≤ r B) (m : 0 ≤ M) (bound : ∀ i x, Q i x ≤ M)
    (a : ∀ i, Book r (n+2) (Q i) (u i))
    (p : ∀ x, Tendsto (fun i => u i x) l (𝓝 (f x))) (B : Connection b) :
    Along f B ∧ ∀ x, Tendsto (fun i => diff (u i) B x) l (𝓝 (diff f B x)) := by
  have lim (x : Connection b) (t : ℝ) :=
    slopes (l:=l) (M:=M*r B) (C:=M*r B*r B)
      (mul_nonneg (mul_nonneg m (nr B)) (nr B))
      (u:=fun i s => u i (shift x B s)) (g:=fun i s => diff (u i) B (shift x B s))
      (h:=fun i s => diff (diff (u i) B) B (shift x B s))
      (f:=fun s => f (shift x B s))
      (fun i => ((a i).step B).1 x) (fun i => (((a i).step B).2.step B).1 x)
      (fun i s => ((((a i).step B).2.step B).2.bound _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bound i _) (nr B)) (nr B)))
      (fun i s => (((a i).step B).2.bound _).trans
        (mul_le_mul_of_nonneg_right (bound i _) (nr B))) (fun s => p (shift x B s)) t
  have q (x : Connection b) : Tendsto (fun i => diff (u i) B x) l (𝓝 (diff f B x)) := by
    simpa only [at_zero,diff] using (lim x 0).2
  refine ⟨fun x t => ?_,q⟩
  rw [tendsto_nhds_unique (q (shift x B t)) (lim x t).2]
  exact (lim x t).1

theorem limit_book (nr : ∀ B, 0 ≤ r B) (m : 0 ≤ M) (bound : ∀ i x, Q i x ≤ M)
    (a : ∀ i, Book r (n+1) (Q i) (u i))
    (p : ∀ x, Tendsto (fun i => u i x) l (𝓝 (f x)))
    (q : ∀ x, Tendsto (fun i => Q i x) l (𝓝 (P x))) :
    Book r n P f := by
  have z (x : Connection b) : ‖f x‖ ≤ P x :=
    le_of_tendsto_of_tendsto' (p x).norm (q x) (fun i => (a i).bound x)
  induction n generalizing f P Q u M with
  | zero => exact z
  | succ n ih =>
    refine ⟨z,fun B => ?_⟩
    obtain ⟨d,j⟩ := limit_step nr m bound a p B
    refine ⟨d,?_⟩
    clear z
    apply ih (M:=M*r B) (Q:=fun i x => Q i x*r B)
      (mul_nonneg m (nr B)) (fun i x => mul_le_mul_of_nonneg_right (bound i x) (nr B))
      (fun i => ((a i).step B).2) j (fun x => (q x).mul_const _)
    intro x
    exact le_of_tendsto_of_tendsto' (j x).norm ((q x).mul_const _)
      (fun i => ((a i).step B).2.bound x)


end UV.SlabPhoton.Contact
