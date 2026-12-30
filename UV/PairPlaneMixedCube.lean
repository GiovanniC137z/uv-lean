import UV.PairPlaneMixedSegment

/-! Split the product law and integrate the first interpolation parameter. -/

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

theorem cube_first (F : Times (d+1) → ℝ) (hF : Continuous F) :
    (∫ θ, F θ ∂cube (Fin (d+1))) =
      ∫ θ, ∫ r, F (Fin.cons r θ) ∂segment ∂cube (Fin d) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have h : MeasurePreserving e (cube (Fin (d+1))) (segment.prod (cube (Fin d))) :=
    measurePreserving_piFinSuccAbove (fun _ => segment) 0
  rw [← h.symm.integral_comp' F,integral_prod_symm (fun p => F (e.symm p)) (h.symm.integrable_comp_of_integrable
    (cube_integrable hF))]
  apply integral_congr_ae
  filter_upwards with θ
  apply integral_congr_ae
  filter_upwards with r
  change F (Fin.insertNth (α := fun _ : Fin (d+1) => ℝ) 0 r θ) = _
  rw [Fin.insertNth_zero']

theorem cube_step (hf : ContDiff ℝ ∞ f) (x : E) (w : Fin (d+1) → E) :
    (∫ θ, mixed f x w θ ∂cube (Fin (d+1))) =
    (∫ θ, mixed f (x + w 0) (Fin.tail w) θ ∂cube (Fin d)) -
    (∫ θ, mixed f x (Fin.tail w) θ ∂cube (Fin d)) := by
  rw [cube_first _ (mixed_continuous hf x w),
    ← integral_sub (cube_integrable (mixed_continuous hf _ _))
      (cube_integrable (mixed_continuous hf _ _))]
  apply integral_congr_ae
  filter_upwards with θ
  have ha (r : ℝ) : affine x w (Fin.cons r θ) = affine x (Fin.tail w) θ + r • w 0 := by
    simp [affine,Fin.sum_univ_succ,Fin.tail_def,add_comm,add_left_comm]
  have hb : affine (x + w 0) (Fin.tail w) θ = affine x (Fin.tail w) θ + w 0 := by
    unfold affine
    abel
  simp only [mixed,ha,hb]
  exact segment_step hf _ _

end UV.PairPlane.Rooted
