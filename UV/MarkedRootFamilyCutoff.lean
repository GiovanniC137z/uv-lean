import UV.MarkedRootOccurrenceSorting
import UV.MarkedRootDuhamelBounds

/-! Common reciprocal cutoffs in finite sums of actual positional Wick
graphs, even when each summand has different loop and photon counts. -/

noncomputable section
namespace UV.MarkedRoot.OrderedAction
open MeasureTheory Real Set Filter UV.SectorPlane
open scoped Topology Classical

variable {b : NormalReciprocalBasis} {J A B : Type*} [Fintype J]

/-- The sum of the individual integrated absolute errors tends to zero.
This permits summands with different simplex spaces and retains their
external probes and finite (possibly signed) symmetry weights. -/
theorem finite_raw_graph_cutoff (L : J → ℕ) (R : (s : J) → RawOccurrenceWord (L s) (A ⊕ B))
    (P : (s : J) → List (Fin (R s).internalList.length × Fin (R s).internalList.length))
    (hP : ∀ s, P s ∈ UV.CurvatureWick.matchings (R s).internalList.length
      (List.ofFn (fun j : Fin (R s).internalList.length => j)))
    (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : (s : J) → (R s).External → NormalReciprocalLattice b)
    (hext : (s : J) → (R s).External → UnitVector OSFourSpace)
    (u v : (s : J) → Fin (P s).length → UnitVector OSFourSpace)
    (coeff : J → ℂ) {d : ℝ} (hd : 1<d) (charge : UV.HeatLinkGround.Charge)
    (hcrit : 6 < d-1 ∨ (d-1=6 ∧ 3*torusVolume b/(16*π^3)<2*UV.HeatLinkGround.charge charge/(d-1))) :
    let W := fun s => (R s).sew (P s) (hP s)
    let f := (UV.HeatLinkGround.lowest hd charge).u
    let Z := ∫ r in Ioc 0 1, weighted (freeLog (basisTrace b a)) f 0 r
    let F := fun (s : J) (z : ℝ × Samples (P s).length (L s) b (W s).SimplexSpace) =>
      (weighted (freeLog (basisTrace b a)) f 0 z.1 *
        (W s).sewnCoefficient a (ext s) (hext s) z.2.2.1 (u s) (v s) z.1 z.2.2.2
          ((W s).simplexFractions z.2.1)) / Z
    Tendsto (fun N => ∑ s, ‖coeff s‖ * ∫ z,
      |({x | retained ((W s).routing a ha (ext s) (u s) (v s)) N x}.indicator (F s) z)-F s z|
        ∂graphLaw (P s).length (L s) b (W s).simplexMeasure) atTop (𝓝 0) := by
  intro W f Z F
  have h (s : J) := ((W s).actual_ground_sewn_cutoff_limit ((R s).sew_allEnds (P s) (hP s))
    a ha (ext s) (hext s) (u s) (v s) hd charge hcrit).const_mul ‖coeff s‖
  simpa only [mul_zero,Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun s _ => h s)

end UV.MarkedRoot.OrderedAction
