import UV.OpticalStateTraceBundle

/-! Apply preparation independence to the actual packet and graph hypotheses, including the sector's own nonzero denominator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.MovingChargedDepth
open Product CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

open UV.SectorPlane UV.NeutralTipPair Rotor

open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

open UV.SlabPhoton.Vacuum UV.CollarEigenmode UV.ContinueCollarHSIdentity
variable (M : Model) {n : ℕ} {X : Type} [MeasurableSpace X]
  {μ : Measure X} [SFinite μ] {F : M.Trial n → X → ℂ}
  {I : Type} [Countable I] [DecidableEq I] (b : M.CarrierBasis I)
  {d e : Preparation} {ρ : State →L[ℂ] State}

theorem magnetic_connected (rd : Represents d.v ρ) (re : Represents e.v ρ)
    (S : Static) {J : Type} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (s : HilbertBasis J ℂ M.Space) {V : ℝ} (v : 0 < V) (P : M.Ticket n)
    (f : M.BundleGraph (M.ports M.meshLaw s b) (portLaw J) b (M.baseData S n) V P μ F)
    (a c : Fin n → Packet) (l r : List (Fin n))
    (hl : exactList (P.left ++ l)) (hr : exactList (P.right ++ r)) :
    let B := M.baseData S n
    let G := M.testedValue a c l r F
    let Z := M.neutralVacuum S
    let W := fun t => M.numerator b B t μ G
    Common ((M.trialLaw n).prod μ) (M.insertionValue b B G) d e ∧
      (W d).value = (W e).value ∧ (Z d).value = (Z e).value ∧
      0 < (Z d).value.re ∧ (Z d).value ≠ 0 ∧
      ((W d).scale (Z d).value⁻¹).value = ((W e).scale (Z e).value⁻¹).value := by
  intro B G Z W
  have j := M.tested_joint a c l r v
    (M.bundle_graph s (M.spacetime_frame M.meshLaw s b) v f) hl hr
  obtain ⟨g,h⟩ := bundle_shared M b B (M.packet_paid v P) j rd re
  have w : (W d).value = (W e).value := h
  have z : (Z d).value = (Z e).value := (neutral_shared M S rd re).2
  refine ⟨g,w,z,(M.sector_strict S d).1,M.own_nonzero S d,?_⟩
  rw [Term.value_scale,Term.value_scale,w,z]

end UV.OpticalMoment.StateTrace
