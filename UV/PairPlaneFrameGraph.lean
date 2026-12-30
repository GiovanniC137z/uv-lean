import UV.PairPlaneFrameBeam

/-! Dominated convergence at every radius and angular datum. The chord majorant is independent of the external beam. Each internal direction is evaluated off its exceptional set at the parameter under consideration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

variable {E Ω δ Z : Type} [Fintype E] [DecidableEq E] [Fintype δ] {n : ℕ}
    {A : E → Fin n → ℝ} (T : Q →ₗᵢ[ℝ] WilsonBallSpace δ)
    (R : WilsonIncidenceBasis A) (a b : E → Direction)
    [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    {F : Data (Leg E Bool) → Ω → ℂ} {L : ℝ}
    [TopologicalSpace Z] [FirstCountableTopology Z] {e u v : Z → Direction}

theorem soft_joint (he : Continuous e) (hu : Continuous u) (hv : Continuous v)
    (hL : 0<L) (h : Bound ν F) (hc : Limit ν F)
    (hg : ProperGraph A) {d : ℝ × Z → Fin n → Q} (hd : Continuous d) :
    ∃ f : C(ℝ × Z,ℂ), ∀ r z, (∫ p,density T R a b L F (fun _ => true) maxwell
      (beam (e z) (u z) (v z) r) (d (r,z)) p ∂(freeMeasure R).prod ν) =
        (r:ℂ)^2 * f (r,z) := by
  let x := fun z : ℝ × Z => beam (e z.2) (u z.2) (v z.2) z.1
  have hx : Continuous x := beam_joint he hu hv
  have hq : Continuous (fun z => ∫ p,graph T R a b L F (fun _ _ => 1) (x z) (d z) p
      ∂(freeMeasure R).prod ν) :=
    continuous_iff_continuousAt.mpr fun _ =>
      graph_continuousAt T R a b hL h hc hg hx.continuousAt hd
  refine ⟨⟨_,(probes_joint he T L u v).mul hq⟩,fun r z => ?_⟩
  change _ = (r:ℂ)^2 * (probes T L (beam (e z) (u z) (v z) r) * (∫ p,
    graph T R a b L F (fun _ _ => 1) (beam (e z) (u z) (v z) r) (d (r,z)) p
      ∂(freeMeasure R).prod ν))
  rw [closed_formula,integral_const_mul,Fintype.prod_bool]
  simp only [beam,lengthAt,Complex.ofReal_mul]
  ring

end UV.PairPlane.Diagonal.Screen
