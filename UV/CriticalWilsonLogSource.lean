import UV.CriticalWilsonLogPhysical

/-! The trace derivative and both order bounds at each sample and real charge, before taking expectations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}
open UV.RelativeSoft UV.RelativeSoft.FlatPhoton UV.RelativeSpectrum UV.HeatLinkDeterminant
open UV.CriticalWilson.MixedNorm
local notation "Slot₀" => HalfIndex ⊕ HalfIndex
variable (B : Chords) (t : DepthPoint) (ξ : UV.HeatLinkMaxwell.Sample)

theorem real_charge (e : ℝ) :
    let a := mark B t ξ 0 e
    let b := mark B t ξ 1 e
    let c := mark B t ξ 2 e
    let q := Q ∘ mark B t ξ 0
    HasDerivAt q (2*(∑' j, diagonal a b j).re) e ∧
    |deriv q e| ≤ 2*√2*√(q e)*‖b‖ ∧
    HasDerivAt (deriv q) (quadratic a b + fderiv ℝ Q a c) e ∧
    |deriv (deriv q) e| ≤ 4*‖b‖^2 + 2*√2*√(q e)*‖c‖ := by
  intro a b c q
  have h := marks_skew B t ξ 0 e
  have k := marks_skew B t ξ 1 e
  have d (k : ℕ) (y : ℝ) : HasDerivAt (mark B t ξ k) (mark B t ξ (k+1) y) y :=
    M_next B.D t.property.1 (B.pos t) B.s B.m ξ k y
  obtain ⟨p,u,v⟩ := curve (marks_skew B t ξ 0) (d 0) (d 1 e)
  exact ⟨p.congr_deriv (h.trace_derivative k),by rw [show deriv q e = _ from p.deriv];exact h.bound k,u,v⟩


end UV.CriticalWilson.LogDeficit
