import UV.PairPlaneMixedCube

/-! Every independent potential difference is the cube integral of an actual mixed derivative, including order zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

def difference (f : E → ℝ) (x : E) (w : Fin d → E) :=
  ∑ y : Split d, parity y * f (corner x w y)

omit [NormedSpace ℝ E] in
theorem difference_step (f : E → ℝ) (x : E) (w : Fin (d+1) → E) :
    difference f x w =
      difference f (x+w 0) (Fin.tail w) - difference f x (Fin.tail w) := by
  unfold difference
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp,Fintype.sum_prod_type,
    Fintype.sum_bool,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [corner,parity,sign,Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.tail_def,
    sub_eq_add_neg,add_assoc]

theorem difference_eq (hf : ContDiff ℝ ∞ f) (x : E) (w : Fin d → E) :
    (∫ θ, mixed f x w θ ∂cube (Fin d)) = difference f x w := by
  induction d generalizing x with
  | zero =>
    simp [mixed,affine,iteratedFDeriv_zero_apply,difference,parity,corner,Split]
  | succ d ih =>
    rw [cube_step hf,difference_step,ih,ih]

theorem difference_global (hf : ContDiff ℝ ∞ f) (x : E) (w : Fin d → E)
    {p : Fin d → Fin n} (hp : Function.Injective p) :
    (∫ θ, mixed f x w (fun i => θ (p i)) ∂cube (Fin n)) = difference f x w := by
  rw [← difference_eq hf]
  have h := cube_coordinates hp
  conv_rhs => rw [← h.map_eq,integral_map h.aemeasurable
    (mixed_continuous hf x w).aestronglyMeasurable]

end UV.PairPlane.Rooted
