import UV.ContinueOrderedHopHardCurrent
import UV.ContinueOrderedCurrentReturn

/-! A finite term in the marked charged path expansion records the original
hop index of each insertion. Its Fourier image is obtained by updating the
same slots, including when several insertions coincide. -/

noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace UV.SectorPlane.HoppingPlacement

def eval {N : ℕ} (A : HoppingPlacement N) (z : Fin N → OrderedHopStep) : ℂ :=
  A.coefficient * (A.insertions.map (fun e => e.2.factor (z e.1))).prod

def combine {N : ℕ} (A B : HoppingPlacement N) : HoppingPlacement N :=
  ⟨A.coefficient*B.coefficient,A.insertions ++ B.insertions⟩

theorem eval_combine {N : ℕ} (A B : HoppingPlacement N) (z : Fin N → OrderedHopStep) :
    (A.combine B).eval z = A.eval z * B.eval z := by
  simp only [combine,eval,List.map_append,List.prod_append]
  ring

def scale {N : ℕ} (c : ℂ) (A : HoppingPlacement N) : HoppingPlacement N := ⟨c*A.coefficient,A.insertions⟩

theorem eval_scale {N : ℕ} (c : ℂ) (A : HoppingPlacement N) (z : Fin N → OrderedHopStep) :
    (A.scale c).eval z = c*A.eval z := by simp only [scale,eval,mul_assoc]

def atSlot {N : ℕ} (j : Fin N) (i : HoppingSlotInsertion) : HoppingPlacement N := ⟨1,[(j,i)]⟩

theorem eval_atSlot {N : ℕ} (j : Fin N) (i : HoppingSlotInsertion) (z : Fin N → OrderedHopStep) :
    (atSlot j i).eval z = i.factor (z j) := by simp [atSlot,eval]

def alongPrefix {N : ℕ} (k : ℕ) (h : k ≤ N) (i : Fin k → HoppingSlotInsertion) : HoppingPlacement N :=
  ⟨1,List.ofFn (fun x => (Fin.castLE h x,i x))⟩

theorem eval_prefix {N : ℕ} (k : ℕ) (h : k ≤ N) (i : Fin k → HoppingSlotInsertion)
    (z : Fin N → OrderedHopStep) :
    (alongPrefix k h i).eval z = ∏ x, (i x).factor (z (Fin.castLE h x)) := by
  simp [alongPrefix,eval,List.prod_ofFn]

def atIndex {N : ℕ} (L : List (Fin N × HoppingSlotInsertion)) (j : Fin N) : List HoppingSlotInsertion :=
  L.filterMap (fun x => if x.1=j then some x.2 else none)

private theorem regroup {N : ℕ} (L : List (Fin N × HoppingSlotInsertion)) (z : Fin N → OrderedHopStep) :
    (∏ j, ((atIndex L j).map (fun a => a.factor (z j))).prod) =
      (L.map (fun e => e.2.factor (z e.1))).prod := by
  induction L with
  | nil => simp [atIndex]
  | cons e L ih =>
    have he (j : Fin N) : ((atIndex (e::L) j).map (fun a => a.factor (z j))).prod =
        (if j=e.1 then e.2.factor (z e.1) else 1)*((atIndex L j).map (fun a => a.factor (z j))).prod := by
      by_cases hj : j=e.1
      · subst j; simp [atIndex]
      · simp [atIndex,hj,Ne.symm hj]
    simp_rw [he]
    rw [prod_mul_distrib,ih]
    simp

/-- The position-space integral of this actual labelled monomial, against
all closed bare hop densities, equals its normalized charged loop integral. -/
theorem fourier {n : ℕ} {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (A : HoppingPlacement (n+1+1)) (S : Fin (n+1+1) → HoppingSlotPair)
    (hMass : ∀ i, |(S i).1.signedMass| = m) :
    (A.coefficient * (((2*Real.pi)^4)⁻¹ • (∫ p : OrderedHopStep, ∏ j,
      (hoppingPlacedSlot (atIndex A.insertions j) (S j)).1.value p.1 *
        ((hoppingPlacedSlot (atIndex A.insertions j) (S j)).2.value σ p.2 : ℂ)))) =
      ∫ d : Fin (n+1) → OrderedHopStep, A.eval (orderedHopStepAt d) *
        ∏ j, hoppingSlotDensity (S j) σ (orderedHopStepAt d j) := by
  rw [orderedHop_placed_joint_fourier hm hσ S _ hMass,←integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun d => ?_)
  rw [prod_mul_distrib,regroup,eval,mul_assoc]

end UV.SectorPlane.HoppingPlacement
