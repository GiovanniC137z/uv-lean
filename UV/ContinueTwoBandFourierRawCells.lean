import UV.ContinueTwoBandFourierDifferences

/-! Unfolding the actual successive differences of the cell vertices.
Each rectangular carry merely permutes the independent winding labels,
including the one on the closing edge. -/

noncomputable section
open MeasureTheory

namespace UV.SectorPlane

def twoBandRawDifferences {n : ℕ} (base : Spatial) (v : Fin n → Spatial) (j : Fin n) : Spatial :=
  v j - Fin.cons (α := fun _ => Spatial) base v j.castSucc

private theorem raw_cons (n : ℕ) (base x : Spatial) (v : Fin n → Spatial) :
    twoBandRawDifferences base (Fin.cons x v) = Fin.cons (x-base) (twoBandRawDifferences x v) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [twoBandRawDifferences]
  · simp [twoBandRawDifferences]

theorem twoBand_vertices_reduce_each {n : ℕ} (a b c : ℝ) (base : Spatial) (v : Fin n → Spatial) :
    twoBandVertexDifferences a b c n base v = fun j => twoBandCellReduce a b c (twoBandRawDifferences base v j) := by
  induction n generalizing base with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨⟨x,z⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Spatial)).surjective v
    change twoBandVertexDifferences a b c (n+1) base (Fin.cons x z) = _
    rw [twoBand_vertex_differences_cons,ih]
    change _ = fun j => twoBandCellReduce a b c (twoBandRawDifferences base (Fin.cons x z) j)
    rw [raw_cons]
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

private def cubeCarry (L : ℝ) (x : Spatial) : OrderedHopWinding :=
  let z := -twoBandCellIndex L L L x
  ![z.1,z.2.1,z.2.2]

private theorem cube_carry_shift (L : ℝ) (x : Spatial) :
    twoBandCellReduce L L L x = x + orderedHopLattice L (cubeCarry L x) := by
  ext j; fin_cases j <;> rfl

private theorem period_add (L : ℝ) (k h : OrderedHopWinding) :
    orderedHopLattice L (k+h) = orderedHopLattice L k + orderedHopLattice L h := by
  ext j; simp [orderedHopLattice,mul_add]

private theorem carry_sum {n : ℕ} (L : ℝ) (d : Fin n → Spatial) (F : (Fin (n+1) → Spatial) → ℂ) :
    (∑' k : Fin (n+1) → OrderedHopWinding, F (fun j => orderedHopSpatialIncrements 0 d j+orderedHopLattice L (k j))) =
    ∑' k : Fin (n+1) → OrderedHopWinding, F (fun j => orderedHopSpatialIncrements 0
      (fun i => twoBandCellReduce L L L (d i)) j + orderedHopLattice L (k j)) := by
  let f := fun i => cubeCarry L (d i)
  let h := orderedHopWindingAllocation n (0,f)
  have hz : orderedHopLattice L 0 = 0 := by ext j; simp [orderedHopLattice]
  have he (j) : orderedHopSpatialIncrements 0 d j + orderedHopLattice L (h j) =
      orderedHopSpatialIncrements 0 (fun i => twoBandCellReduce L L L (d i)) j := by
    simpa only [hz,cube_carry_shift] using congrFun (orderedHop_lift_allocation L 0 f d) j
  rw [←(Equiv.addLeft h).tsum_eq]
  apply tsum_congr; intro k
  apply congrArg F; funext j
  change _ + orderedHopLattice L (h j+k j) = _
  rw [period_add,←add_assoc,he]

theorem twoBand_raw_vertex_winding_unfold {n : ℕ} {L : ℝ} (hL : 0 < L) (base : Spatial)
    (F : (Fin (n+1) → Spatial) → ℂ) (hf : Measurable F)
    (hpoint : ∀ v : Fin n → Spatial, Summable (fun k : Fin (n+1) → OrderedHopWinding =>
      F (fun j => orderedHopSpatialIncrements 0 v j + orderedHopLattice L (k j))))
    (hi : ∀ w, Integrable (fun z => F (orderedHopSpatialIncrements (orderedHopLattice L w) z)))
    (hs : Summable (fun w => ∫ z, ‖F (orderedHopSpatialIncrements (orderedHopLattice L w) z)‖)) :
    (∫ v in orderedHopSpatialCell L n, ∑' k : Fin (n+1) → OrderedHopWinding,
      F (fun j => orderedHopSpatialIncrements 0 (twoBandRawDifferences base v) j+orderedHopLattice L (k j))) =
      ∑' w : OrderedHopWinding, ∫ z : Fin n → Spatial, F (orderedHopSpatialIncrements (orderedHopLattice L w) z) := by
  rw [←twoBand_vertex_winding_unfold hL base F hf hpoint hi hs]
  apply integral_congr_ae
  apply ae_of_all; intro v
  simpa only [twoBand_vertices_reduce_each] using carry_sum L (twoBandRawDifferences base v) F

end UV.SectorPlane
