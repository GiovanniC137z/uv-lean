import UV.PhotonLimitDecode
import UV.PhotonLimitMixedPositive

/-! A common L² approximation extends the Weyl inequality to arbitrary square-integrable functions of countably many observed coordinates. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]
variable {D:Law}
open Submodule

open UV.OpticalMoment Magnetic
namespace State
variable (X Y:State D F)


variable {X Y}
def observeSeries {J:Type} (f:J→F) (P:State D F) (ω:D.Ω):J→ℝ:=fun j=>P.z ω (f j)
theorem PositivePair.countable (h:X.PositivePair Y) {J:Type} [Countable J] (f:J→F)
    {g:(J→ℝ)→ℂ} (m:Measurable g)
    (a:MemLp (g ∘ observeSeries f X) 2 D.μ) (b:MemLp (g ∘ observeSeries f Y) 2 D.μ):
    positive (∫ ω,g (observeSeries f X ω)*conj (g (observeSeries f Y ω)) ∂D.μ):=by
  have e (P:State D F) (ω:D.Ω):g (observeSeries f P ω)=(g ∘ decode) (P.record f ω):=by
    rw [Function.comp_apply,decode_record];rfl
  have u (P:State D F):g ∘ observeSeries f P=(g ∘ decode) ∘ P.record f:=funext (e P)
  rw [u] at a b
  simp only [e]
  apply Mixed.extend (m.comp decode_m) (X.record_m f) (Y.record_m f) _ a b
  intro v
  exact h.cont ⟨fun y=>v (sampleSeries f y),v.continuous.comp (series_ct f)⟩

end State

end Testing
end UV.PhotonLimit
