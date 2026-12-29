import UV.OpticalEndpointBundleDiagram
import UV.OpticalEndpointBundleSector
import UV.OpticalEndpointBundleContinuousCycle

/-! At fixed depth calibration and fixed graph costs the bound works in every flux sector and every spatial basis. The classical factor has been removed. Only the normalized result divides by the individual vacuum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

open UV.SlabPhoton.Vacuum Rotor


variable {n:ℕ} {V:ℝ} (v:0<V) (P:M.Ticket n) (C:ℝ) (d:Preparation)

include v
theorem magnetic_graph_bound :
    ∃ D:ℝ,0≤D ∧ ∀ {I J:Type} [Countable I] [DecidableEq I]
      [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
      (b:M.CarrierBasis I) (s:HilbertBasis J ℂ M.Space)
      (B:M.LiftData n),M.determinantRate B=C→
      ∀ {Y:Type} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν] {G:M.Trial n→Y→ℂ},
        M.BundleGraph (M.ports M.meshLaw s b) (portLaw J) b B V P ν G→
        ∀ (a c:Fin n→Packet) (l r:List (Fin n)),exactList (P.left++l)→exactList (P.right++r)→
        let W:=M.numerator b B d ν (M.testedValue a c l r G)
        W.good ∧ W.mass≤D*(∑' i,‖d.v i‖^2) := by
  obtain ⟨D,g,h⟩:=M.numerators_uniform (M.packet_paid v P) C d
  refine ⟨D,g,?_⟩
  intro I J _ _ _ _ _ b s B hB Y _ ν _ G f a c l r hl hr
  exact h b B hB ν
    (M.tested_joint a c l r v (M.bundle_graph s (M.spacetime_frame M.meshLaw s b) v f) hl hr)

theorem constitutive_magnetic_uv :
    ∃ D:ℝ,0≤D ∧ ∀ {I J:Type} [Countable I] [DecidableEq I]
      [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
      (b:M.CarrierBasis I) (s:HilbertBasis J ℂ M.Space) (S:Static),M.fieldRate S=C→
      ∀ {Y:Type} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν] {G:M.Trial n→Y→ℂ},
        M.BundleGraph (M.ports M.meshLaw s b) (portLaw J) b (M.baseData S n) V P ν G→
        ∀ (a c:Fin n→Packet) (l r:List (Fin n)),exactList (P.left++l)→exactList (P.right++r)→
        let W:=M.numerator b (M.baseData S n) d ν (M.testedValue a c l r G)
        let Z:=M.neutralVacuum S d
        let R:=W.scale Z.value⁻¹
        let A:=D*(∑' i,‖d.v i‖^2)
        W.good ∧ W.mass≤A ∧ Z.good ∧ 0<Z.value.re ∧ Z.value.im=0 ∧ Z.value≠0 ∧
        R.good ∧ R.value=W.value/Z.value ∧ R.mass≤A/‖Z.value‖ := by
  obtain ⟨D,g,h⟩:=M.magnetic_sectors (M.packet_paid v P) C d
  refine ⟨D,g,?_⟩
  intro I J _ _ _ _ _ b s S hS Y _ ν _ G f a c l r hl hr
  exact h b S hS ν
    (M.tested_joint a c l r v (M.bundle_graph s (M.spacetime_frame M.meshLaw s b) v f) hl hr)

end Model

end UV.OpticalMoment
