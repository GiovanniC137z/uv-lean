import UV.ContinueTwoBandFourierOrderedPolygon
import UV.ContinueTwoBandFourierWilsonPath

/-! Along the geometric polygon both displacements point from the current
vertex to the next. Reversing the carrier lag exchanges retarded and
advanced weights and contributes one minus sign per hop. Their product
on the even polygon is positive. -/

noncomputable section
open MeasureTheory

namespace UV.SectorPlane

def twoBandForwardStep (a b c : ℝ) (w : TwoBandWinding) (x y : TwoBandPoint) : OrderedHopStep :=
  (y.1-x.1,y.2-x.2+repairTorusMomentum a b c w)

theorem twoBand_forward_onsite_weight (upper : Bool) (m σ a b c : ℝ)
    (w : TwoBandWinding) (x y : TwoBandPoint) :
    orderedHopOrientedWeight m σ upper (twoBandLiftedStep a b c w x y) =
      -orderedHopOrientedWeight m σ (!upper) (twoBandForwardStep a b c w x y) := by
  cases upper <;> rcases lt_trichotomy x.1 y.1 with h|h|h <;>
    simp [orderedHopOrientedWeight,twoBandLiftedStep,twoBandForwardStep,orderedHopDensity,
      sub_pos,sub_neg,h,h.not_gt,abs_sub_comm x.1 y.1]

theorem twoBand_forward_steps_close {n : ℕ} (a b c : ℝ) (w : Fin n → TwoBandWinding)
    (v : Fin n → TwoBandPoint) :
    (∑ j, twoBandForwardStep a b c (w j) (v j) (v (finRotate n j))) =
      ((0 : ℝ), repairTorusMomentum a b c (∑ j, w j)) := by
  have h := twoBand_lifted_steps_close a b c w v
  apply Prod.ext
  · simp only [Prod.fst_sum,twoBandForwardStep,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (finRotate n) (fun j => (v j).1),sub_self]
  · simpa only [Prod.snd_sum,twoBandLiftedStep,twoBandForwardStep] using congrArg Prod.snd h

/-- The integral of the real spacetime connection along every geometric
edge of the polygon. The time leg precedes the spatial segment. -/
def twoBandPhysicalPolygon (n : ℕ) (A : TwoBandPoint → Spatial →L[ℝ] ℝ) (φ : TwoBandPoint → ℝ)
    (m q g σ a b c : ℝ) (w : Fin (2*n+2) → TwoBandWinding) (v : Fin (2*n+2) → TwoBandPoint) : ℂ :=
  ∏ j : Fin (2*n+2),
    let x := v j
    let y := v (finRotate _ j)
    (g * orderedHopOrientedWeight m σ (decide (j.val%2=0)) (twoBandForwardStep a b c (w j) x y) : ℝ) *
      Complex.exp (Complex.I * (q:ℂ) * (twoBandDirectedLinkAction A φ a b c (w j) x y : ℝ))

theorem twoBand_physical_polygon_eq (n : ℕ) {A : TwoBandPoint → Spatial →L[ℝ] ℝ}
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {a b c : ℝ} (hA : twoBandSpatiallyPeriodic a b c A)
    (m q g σ : ℝ) (w : Fin (2*n+2) → TwoBandWinding) (v : Fin (2*n+2) → TwoBandPoint) :
    twoBandOrientedPolygon n A φ m q g σ a b c w v = twoBandPhysicalPolygon n A φ m q g σ a b c w v := by
  unfold twoBandOrientedPolygon twoBandPhysicalPolygon
  let F := fun j : Fin (2*n+2) =>
    (g * orderedHopOrientedWeight m σ (decide (j.val%2=0)) (twoBandForwardStep a b c (w j) (v j) (v (finRotate _ j))) : ℝ) *
      Complex.exp (Complex.I * (q:ℂ) * (twoBandDirectedLinkAction A φ a b c (w j) (v j) (v (finRotate _ j)) : ℝ))
  change _ = ∏ j, F j
  calc
    _ = ∏ j, -(F j) := by
      apply Finset.prod_congr rfl; intro j _
      dsimp only
      rw [twoBand_periodic_link_phase _ hφ hA,twoBand_forward_onsite_weight]
      by_cases h : j.val%2=0 <;> simp [h,F]
    _ = _ := by
      have hpow : (-1:ℂ)^(2*n+2) = 1 := by rw [show 2*n+2 = 2*(n+1) by omega,pow_mul]; norm_num
      rw [Finset.prod_neg,Finset.card_univ,Fintype.card_fin,hpow,one_mul]

theorem twoBand_slab_periodic_physical_paths (T : ℝ) {A : TwoBandPoint → Spatial →L[ℝ] ℝ}
    (hA : Continuous A) {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {σ a b c : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hperiod : twoBandSpatiallyPeriodic a b c A) (n : ℕ) :
    let μ := Measure.pi (fun _ : Fin (2*n+2) => twoBandSlabMeasure T a b c)
    let F := twoBandPhysicalPolygon n A φ m q g σ a b c
    Summable (fun w => ∫ v, ‖F w v‖ ∂μ) ∧ HasSum (fun w => ∫ v, F w v ∂μ)
      (twoBandSlabClosedCycle T hA hφ hm q g hσ ha hb hc n) := by
  simpa only [twoBand_physical_polygon_eq n hφ hperiod] using
    twoBand_slab_signed_ordered_paths T hA hφ hm q g hσ ha hb hc n

end UV.SectorPlane
