import UV.PairPlaneMixedGate
import UV.PairPlaneMixedRoute
import UV.PairPlaneMixedSegment

/-! Separate spin labels from potential labels in the full alternating sum. The Fourier root remains fixed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

variable {v : Word j n}

def switches (hv : multilinear v) (z : Split j) :
    Split n ≃ Split (marks v z) × (Curl v z → Bool) :=
  (Equiv.arrowCongr (ordering hv z).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem switches_left (hv : multilinear v) (z : Split j)
    (b : Split (marks v z)) (s : Curl v z → Bool) (i) :
    (switches hv z).symm (b,s) (proj v z i) = b i := by
  have h := congrArg (fun p => p.1 i) ((switches hv z).apply_symm_apply (b,s))
  exact h

theorem switches_right (hv : multilinear v) (z : Split j)
    (b : Split (marks v z)) (s : Curl v z → Bool) (i) :
    (switches hv z).symm (b,s) (sLabel v z i) = s i := by
  have h := congrArg (fun p => p.2 i) ((switches hv z).apply_symm_apply (b,s))
  exact h

theorem switches_route (q : Wave n) (v : Word j n) (z : Split j)
    (y : Split n) (hy : ∀ i, y (sLabel v z i) = true) :
    route (toggle q y) v =
    corner (base q v z) (dir q v z) (fun i => y (proj v z i)) := by
  rw [route_split _ _ z,corner]
  congr 1
  · simp [base,toggle,hy]
  · refine Finset.sum_congr rfl fun i _ => ?_
    ext1 l
    cases h : y (proj v z i) <;> simp [dir,jump,toggle,h]

theorem switches_parity (hv : multilinear v) (z : Split j)
    (y : Split n) (hy : ∀ i, y (sLabel v z i) = true) :
    parity y = parity (fun i => y (proj v z i)) := by
  unfold parity
  rw [← product_split hv z (fun i => sign (y i))]
  simp [hy,sign]

end UV.PairPlane.Rooted
