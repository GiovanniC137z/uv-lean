import UV.ContinueTwoBandFourierWinding
import UV.ContinueOrderedHopTrace
import UV.ContinueOrderedHopWindingCost

/-! At distinct carrier times each actual lifted matrix entry is exactly
the signed ordered-hop density, multiplied by the real hopping and the
two Wilson transports. A cyclic sequence of these steps has zero total
carrier displacement and its true total spatial winding. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace UV.SectorPlane

def twoBandLiftedStep (a b c : ℝ) (w : TwoBandWinding) (x y : TwoBandPoint) : OrderedHopStep :=
  (x.1-y.1,y.2-x.2+repairTorusMomentum a b c w)

def twoBandLiftedPhase (upper : Bool) (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (q a b c : ℝ) (w : TwoBandWinding) (x y : TwoBandPoint) : ℂ :=
  let z := (twoBandLiftedStep a b c w x y).2
  twoBandOnsiteTransport φ q x.1 y.1 x.2 *
    (if upper then twoBandSpatialWilson A q y.1 x.2 z else conj (twoBandSpatialWilson A q y.1 y.2 (-z)))

theorem twoBand_lifted_phase_unit (upper : Bool) (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (q a b c : ℝ) (w : TwoBandWinding) (x y : TwoBandPoint) :
    ‖twoBandLiftedPhase upper A φ q a b c w x y‖ = 1 := by
  cases upper <;> simp [twoBandLiftedPhase,twoBand_spatial_wilson_unit,twoBand_onsite_transport_unit]

private theorem lattice_neg (a b c : ℝ) (w : TwoBandWinding) :
    repairTorusMomentum a b c (-w) = -repairTorusMomentum a b c w := by
  ext j; fin_cases j <;> simp [repairTorusMomentum]

theorem twoBand_winding_step_weight (upper : Bool) (A : TwoBandPoint → Spatial →L[ℝ] ℝ)
    (φ : TwoBandPoint → ℝ) (m q g σ a b c : ℝ) (w : TwoBandWinding) (x y : TwoBandPoint)
    (hx : x.2 ∈ twoBandTorusCell a b c) (hy : y.2 ∈ twoBandTorusCell a b c) (ht : x.1 ≠ y.1) :
    twoBandSlabWindingHop upper A φ m q g σ a b c w x y =
      (g * orderedHopOrientedWeight m σ upper (twoBandLiftedStep a b c w x y) : ℝ) *
        twoBandLiftedPhase upper A φ q a b c w x y := by
  rw [twoBandSlabWindingHop,if_pos ⟨hx,hy⟩]
  let z := y.2-x.2+repairTorusMomentum a b c w
  have hz : x.2-y.2+repairTorusMomentum a b c (-w) = -z := by
    unfold z
    rw [lattice_neg]; abel
  have hd : twoBandDisplacementDensity σ (-z) = twoBandDisplacementDensity σ z := by
    simp [twoBandDisplacementDensity]
  have hd' : twoBandDisplacementDensity σ (-repairTorusMomentum a b c w + (x.2-y.2)) = twoBandDisplacementDensity σ (y.2-x.2+repairTorusMomentum a b c w) := by
    rw [show -repairTorusMomentum a b c w + (x.2-y.2) = -z by unfold z; abel,hd]
  have htype : twoBandSlabTemporalFactor upper φ m q x y =
      ((if upper then (if y.1 ≤ x.1 then (1 : ℝ) else 0) else (if x.1 < y.1 then -1 else 0)) *
        Real.exp (-m*|x.1-y.1|) : ℝ) * twoBandOnsiteTransport φ q x.1 y.1 x.2 := rfl
  cases upper <;> rcases lt_or_gt_of_ne ht with h|h <;>
    simp [htype,twoBandWindingHop,twoBandLiftedStep,twoBandLiftedPhase,orderedHopOrientedWeight,orderedHopDensity,
      h,h.le,h.not_gt,h.not_ge,sub_pos,sub_neg,hz,z,hd'] <;> ring

private def periodMap (a b c : ℝ) : TwoBandWinding →+ Spatial where
  toFun := repairTorusMomentum a b c
  map_zero' := by ext j; fin_cases j <;> simp [repairTorusMomentum]
  map_add' w v := by ext j; fin_cases j <;> simp [repairTorusMomentum,mul_add]

theorem twoBand_lifted_steps_close {n : ℕ} (a b c : ℝ) (w : Fin n → TwoBandWinding)
    (v : Fin n → TwoBandPoint) :
    (∑ j, twoBandLiftedStep a b c (w j) (v j) (v (finRotate n j))) =
      ((0 : ℝ), repairTorusMomentum a b c (∑ j, w j)) := by
  apply Prod.ext
  · simp only [Prod.fst_sum,twoBandLiftedStep,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (finRotate n) (fun j => (v j).1),sub_self]
  · simp only [Prod.snd_sum,twoBandLiftedStep,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (finRotate n) (fun j => (v j).2),sub_self,zero_add]
    exact (map_sum (periodMap a b c) w Finset.univ).symm

def twoBandWindingVector (w : TwoBandWinding) : OrderedHopWinding := ![w.1,w.2.1,w.2.2]

theorem twoBand_winding_closing_step {n : ℕ} (L : ℝ) (w : Fin (n+1) → TwoBandWinding)
    (v : Fin (n+1) → TwoBandPoint) :
    let D := fun j => twoBandLiftedStep L L L (w j) (v j) (v (finRotate _ j))
    D 0 = orderedHopWindClose L (twoBandWindingVector (∑ j, w j)) (fun j => D j.succ) := by
  intro D
  have h : (∑ j,D j) = ((0:ℝ),repairTorusMomentum L L L (∑ j,w j)) := twoBand_lifted_steps_close _ _ _ _ _
  rw [Fin.sum_univ_succ] at h
  have he : orderedHopLattice L (twoBandWindingVector (∑ j,w j)) = repairTorusMomentum L L L (∑ j,w j) := by
    ext j; fin_cases j <;> rfl
  apply Prod.ext
  · have ht := congrArg Prod.fst h
    change (D 0).1 + (∑ j : Fin n, D j.succ).1 = 0 at ht
    change (D 0).1 = -(∑ j : Fin n, D j.succ).1
    linarith
  · have hx := congrArg Prod.snd h
    change (D 0).2 + (∑ j : Fin n, D j.succ).2 = repairTorusMomentum L L L (∑ j, w j) at hx
    change (D 0).2 = orderedHopLattice L _ + -(∑ j : Fin n, D j.succ).2
    rw [he,←hx]
    abel

end UV.SectorPlane
