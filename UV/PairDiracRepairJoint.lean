import UV.PairDiracRepairMatch
import UV.PairDiracRepairEnvelope

/-! Absolute integration over the joint carriers, reciprocal indices, auxiliary chord coordinates and independent photon transfers. The matching equation only pairs the list of ends of the graph. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

variable {J X Y : Type} [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] (M : Model) {a : ℝ} (L : J → Line)
    (ρ : Measure X) [IsFiniteMeasure ρ]

abbrev PhaseSpace (J X : Type) := Momenta J × X

def combined (A : PhaseSpace J X → Y → ℂ) (z : PhaseSpace J X × Y) :=
  wickValue M L z.1.1 * A z.1 z.2

theorem joint_graph (ha : 0<a) {A : PhaseSpace J X → Y → ℂ}
    {p : PhaseSpace J X → ℝ} (he : Estimate ν A p)
    (matchEnds : ∀ z, p z = wickPay M a L z.1) :
    ∃ B : ℝ, Absolute (((photons J).prod ρ).prod ν) (combined M L A) B := by
  obtain ⟨C,_,hc⟩ := he.bound
  let g := fun z : PhaseSpace J X => ‖wickValue M L z.1‖*(C*wickPay M a L z.1)
  have hm : Measurable (combined M L A) :=
    ((wick_meas M L).comp (measurable_fst.comp measurable_fst)).mul he.meas
  have hi : Integrable g ((photons J).prod ρ) := by
    have h := ((wick_finite M L ha).const_mul C).mul_prod
      (integrable_const (1:ℝ) (μ:=ρ))
    refine h.congr (ae_of_all _ fun z => ?_)
    change C*(‖wickValue M L z.1‖ * wickPay M a L z.1)*1 =
      ‖wickValue M L z.1‖*(C*wickPay M a L z.1)
    ring
  refine ⟨_,absolute_joint hm hi (fun z => ?_)⟩
  have h := (hc z).scale (wickValue M L z.1)
  rw [matchEnds] at h
  exact h

end UV.FixedShell
