import UV.ContinueRealPoleAtom
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Operator-norm extraction of a real spectral atom on both characters
of the prescribed vectorial pole, including at accumulation energies. -/

noncomputable section
open Filter MeasureTheory UV.Carrier
open scoped Topology Matrix.Norms.L2Operator
namespace UV.SectorPlane

/-- The two atom errors vanish in the operator norm of the finite Euclidean
slot space, uniformly over its unit readouts. -/
theorem Plane.closing_pole_atom_operator_norm {E ι : Type*}
    [NormedAddCommGroup E] [Fintype ι] [DecidableEq ι]
    (diamond : Plane E) (ε : Evolution) (M : Matrix ι ι (ComplexMeasure ℝ)) (e : ℝ) :
    let A : Matrix ι ι ℂ := fun i j => M i j {e}
    let F (z : ℂ) : Matrix ι ι ℂ := fun i j =>
      (z + (e : ℂ)) * closingMeasureEntryIntegral M (fun x => (z + (x : ℂ))⁻¹) i j
    Tendsto (fun h : Height =>
      let z := quotientCharacterEquiv (diamond.poleDenominator ε h (-e))
      (‖F z.1 - A‖, ‖F z.2 - A‖)) poleBoundaryHeights (𝓝 (0, 0)) := by
  intro A F
  let z := fun h : Height => quotientCharacterEquiv (diamond.poleDenominator ε h (-e))
  have entries (i j : ι) := diamond.closing_measured_pole_atom ε M e i j
  have first : Tendsto (fun h => F (z h).1) poleBoundaryHeights (𝓝 A) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (entries i j).fst_nhds
  have second : Tendsto (fun h => F (z h).2) poleBoundaryHeights (𝓝 A) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (entries i j).snd_nhds
  exact (tendsto_iff_norm_sub_tendsto_zero.mp first).prodMk_nhds
    (tendsto_iff_norm_sub_tendsto_zero.mp second)

end UV.SectorPlane
