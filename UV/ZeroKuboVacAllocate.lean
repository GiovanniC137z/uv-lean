import UV.ZeroKuboVacTriangular

/-! Independent windings may equivalently be indexed by their sum and all lifts except the return leg. The actual order of the polygon is preserved. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R : ℝ}

def allocation (n : ℕ) : Wind × (Fin n → Wind) ≃ (Fin (n+1) → Wind) where
  toFun z := Fin.snoc (α:=fun _ => Wind) z.2 (z.1-∑ j,z.2 j)
  invFun f := (∑ j,f j,fun j => f j.castSucc)
  left_inv z := by simp [Fin.sum_univ_castSucc]
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [Fin.sum_univ_castSucc]

def ringWalk (R : ℝ) (w : Wind) (d : Walk n) : Walk (n+1) :=
  Fin.snoc (α:=fun _ => Step) d (lifts R w-∑ j,d j)

theorem ring_first (R : ℝ) (w : Wind) (d : Walk n) (j : Fin n) :
    ringWalk R w d j.castSucc=d j := by simp [ringWalk]

theorem ring_last (R : ℝ) (w : Wind) (d : Walk n) :
    ringWalk R w d (Fin.last n)=orderedHopWindClose (side R) w d := by
  rw [ringWalk,Fin.snoc_last]
  change (0,orderedHopLattice (side R) w)-(∑ j,d j)=_
  apply Prod.ext <;> simp [orderedHopWindClose,orderedHopClosingStep,sub_eq_add_neg]

theorem ring_cont (R : ℝ) (w : Wind) :
    Continuous (ringWalk R w (n:=n)) := by
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [ringWalk,Fin.snoc_last]
    fun_prop
  simp only [ring_first]
  exact continuous_apply _

theorem ring_closed (R : ℝ) (w : Wind) (d : Walk n) : closed R w (ringWalk R w d) := by
  simp [closed,ringWalk,Fin.sum_univ_castSucc]
  rfl

theorem ring_length (R : ℝ) (w : Wind) (d : Walk n) :
    length (ringWalk R w d) = orderedHopWindLength (side R) w d := by
  rw [length,Fin.sum_univ_castSucc,ring_last,add_comm]
  simp only [orderedHopWindLength,ring_first]

theorem determined {w : Wind} {D : Walk (n+1)} (hc : closed R w D) :
    D=ringWalk R w (fun i : Fin n => D i.castSucc) := by
  funext j
  refine Fin.lastCases ?_ (fun j => (ring_first R w (fun i : Fin n => D i.castSucc) j).symm) j
  rw [ringWalk,Fin.snoc_last]
  rw [closed,Fin.sum_univ_castSucc] at hc
  exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans hc)

theorem allocate (R : ℝ) (w : Wind) (h : Fin n → Wind) (z : Step) (v : Walk n) :
    cycle R (allocation n (w,h)) (rootJoin z v) =
    ringWalk R w (fun i => raw z v i+lifts R (h i)) := by
  have hs : (∑ j, allocation n (w,h) j)=w := by
    simp [allocation,Fin.sum_univ_castSucc]
  have hc := cycle_closed R (allocation n (w,h)) (rootJoin z v)
  rw [hs] at hc
  rw [determined hc]
  apply congrArg (ringWalk R w)
  funext i
  rw [cycle,rotate_cast]
  simp [allocation,rootJoin,raw]

end UV.SlabPhoton.Vacuum
