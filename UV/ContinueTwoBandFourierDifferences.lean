import UV.ContinueTwoBandFourierVertexCell
import UV.ContinueOrderedHopCells

/-! In based cyclic integrals the independent cell vertices can be replaced
by successive reduced displacements with exactly the same product measure.
Together with the lattice unfolding this gives the signed spatial integral
in the winding sectors of the covering space. -/

noncomputable section
open MeasureTheory Set

namespace UV.SectorPlane

private def splitPositions (n : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Spatial) 0

def twoBandVertexDifferences (a b c : ℝ) : (n : ℕ) → Spatial → (Fin n → Spatial) → (Fin n → Spatial)
  | 0, _, v => v
  | n+1, base, v =>
    let h := splitPositions n v
    (splitPositions n).symm (twoBandCellReduce a b c (h.1-base),twoBandVertexDifferences a b c n h.1 h.2)

theorem twoBand_vertex_differences_cons (a b c : ℝ) (n : ℕ) (base x : Spatial) (v : Fin n → Spatial) :
    twoBandVertexDifferences a b c (n+1) base (Fin.cons x v) =
      Fin.cons (twoBandCellReduce a b c (x-base)) (twoBandVertexDifferences a b c n x v) := by
  simp [twoBandVertexDifferences,splitPositions,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv]

private theorem differences_measurable (a b c : ℝ) (n : ℕ) :
    Measurable (fun p : Spatial × (Fin n → Spatial) => twoBandVertexDifferences a b c n p.1 p.2) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have h : Measurable (fun p : Spatial × (Fin (n+1) → Spatial) => splitPositions n p.2) := (splitPositions n).measurable.comp measurable_snd
    exact (splitPositions n).symm.measurable.comp (((twoBand_cell_reduce_measurable a b c).comp
      ((measurable_fst.comp h).sub measurable_fst)).prodMk (ih.comp h))

theorem twoBand_vertex_differences_preserving {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) (base : Spatial) :
    let μ := (volume : Measure Spatial).restrict (twoBandTorusCell a b c)
    MeasurePreserving (twoBandVertexDifferences a b c n base)
      (Measure.pi (fun _ => μ)) (Measure.pi (fun _ => μ)) := by
  intro μ
  induction n generalizing base with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
    have hs := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
    have hskew := (twoBand_cell_origin_preserving ha hb hc base).skew_product
      (differences_measurable a b c n) (ae_of_all μ fun x => (ih x).map_eq)
    exact hs.symm.comp (hskew.comp hs)

private theorem cube_pi (L : ℝ) (n : ℕ) :
    Measure.pi (fun _ : Fin n => (volume : Measure Spatial).restrict (twoBandTorusCell L L L)) =
      volume.restrict (orderedHopSpatialCell L n) := by
  have hs : orderedHopSpatialCell L n = Set.univ.pi (fun _ : Fin n => twoBandTorusCell L L L) := by
    ext z
    change (∀ i j, z i j ∈ Ico 0 L) ↔ ∀ i ∈ Set.univ, (z i 0 ∈ Ico 0 L ∧ z i 1 ∈ Ico 0 L ∧ z i 2 ∈ Ico 0 L)
    constructor
    · exact fun h i _ => ⟨h i 0,h i 1,h i 2⟩
    · intro h i j
      fin_cases j
      · exact (h i (mem_univ _)).1
      · exact (h i (mem_univ _)).2.1
      · exact (h i (mem_univ _)).2.2
  rw [hs]
  exact (Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure Spatial)) (fun _ => twoBandTorusCell L L L)).symm

theorem twoBand_vertex_winding_unfold {n : ℕ} {L : ℝ} (hL : 0 < L) (base : Spatial)
    (F : (Fin (n+1) → Spatial) → ℂ) (hf : Measurable F)
    (hpoint : ∀ v : Fin n → Spatial, Summable (fun k : Fin (n+1) → OrderedHopWinding =>
      F (fun j => orderedHopSpatialIncrements 0 v j + orderedHopLattice L (k j))))
    (hi : ∀ w, Integrable (fun z => F (orderedHopSpatialIncrements (orderedHopLattice L w) z)))
    (hs : Summable (fun w => ∫ z, ‖F (orderedHopSpatialIncrements (orderedHopLattice L w) z)‖)) :
    (∫ v in orderedHopSpatialCell L n, ∑' k : Fin (n+1) → OrderedHopWinding,
      F (fun j => orderedHopSpatialIncrements 0 (twoBandVertexDifferences L L L n base v) j + orderedHopLattice L (k j))) =
      ∑' w : OrderedHopWinding, ∫ z : Fin n → Spatial, F (orderedHopSpatialIncrements (orderedHopLattice L w) z) := by
  let G := fun v : Fin n → Spatial => ∑' k : Fin (n+1) → OrderedHopWinding,
    F (fun j => orderedHopSpatialIncrements 0 v j + orderedHopLattice L (k j))
  have hterm (k : Fin (n+1) → OrderedHopWinding) : Measurable (fun v : Fin n → Spatial =>
      F (fun j => orderedHopSpatialIncrements 0 v j + orderedHopLattice L (k j))) := by
    apply hf.comp
    apply measurable_pi_lambda
    intro j
    refine Fin.cases ?_ (fun i => (measurable_pi_apply i).add measurable_const) j
    exact (measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).add measurable_const
  have hg : Measurable G := measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset (Fin (n+1) → OrderedHopWinding)))
    (fun s => Finset.measurable_sum s (fun k _ => hterm k)) (tendsto_pi_nhds.mpr fun v => (hpoint v).hasSum)
  have hp := twoBand_vertex_differences_preserving hL hL hL n base
  dsimp only at hp
  rw [cube_pi] at hp
  have hm := integral_map hp.measurable.aemeasurable (hg.aestronglyMeasurable (μ := Measure.map _ (volume.restrict (orderedHopSpatialCell L n))))
  rw [hp.map_eq] at hm
  exact hm.symm.trans (orderedHop_torus_integral hL F hi hs)

end UV.SectorPlane
