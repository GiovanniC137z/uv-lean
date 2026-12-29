import UV.OpticalEndpointBundleNumerator
import UV.OpticalEndpointBundleClassical

/-! Absolute unnormalized and sector-normalized estimates with no factor from the classical action. The uniform constant does not depend on the unitary parallel transport or on the carrier frame. -/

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


variable {n:ℕ} {V:ℝ} {P:M.Ticket n}
theorem static_rate (S:Static) (n:ℕ) :
    M.determinantRate (M.baseData S n)=M.T*M.fieldRate S := by
  rw [determinantRate,M.slab_volume]
  rfl

theorem magnetic_sectors {R₀:M.Path→ℝ} (a:M.Affordable R₀) (C:ℝ) (d:Preparation) :
    ∃ D:ℝ,0≤D ∧ ∀ {I:Type} [Countable I] [DecidableEq I] (b:M.CarrierBasis I)
      (S:Static), M.fieldRate S=C→
      ∀ {Y:Type} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν] {G:M.Trial n→Y→ℂ},
        M.JointPiece R₀ ν G→
        let W:=M.numerator b (M.baseData S n) d ν G
        let Z:=M.neutralVacuum S d
        let R:=W.scale Z.value⁻¹
        let A:=D*(∑' i,‖d.v i‖^2)
        W.good ∧ W.mass≤A ∧ Z.good ∧ 0<Z.value.re ∧ Z.value.im=0 ∧ Z.value≠0 ∧
        R.good ∧ R.value=W.value/Z.value ∧ R.mass≤A/‖Z.value‖ := by
  obtain ⟨D,g,h⟩:=M.numerators_uniform a (M.T*C) d
  refine ⟨D,g,?_⟩
  intro I _ _ b S hS Y _ ν _ G f W Z R A
  have q:=h b (M.baseData S n) (by rw [M.static_rate,hS]) ν f
  obtain ⟨i,l⟩:=M.sector_strict S d
  refine ⟨q.1,q.2,M.neutral_good S d,i,l,M.own_nonzero S d,Term.good_scale q.1 _,?_,?_⟩
  · rw [Term.value_scale,div_eq_inv_mul]
  change (∫ x,‖Z.value⁻¹*W.val x‖ ∂W.μ)≤_
  simp only [norm_mul,norm_inv,integral_const_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left q.2 (by positivity)

end Model

end UV.OpticalMoment
