import UV.NeutralPairMatrix
import UV.NeutralFinishLift
import UV.ContinueSeamClockLimit
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology

/-- Coordinates of the **free** blocks. Here projection extracts the
constant centre and zero-photon component in the one-pair sector,
written on the lift at the relative coordinate with a Gaussian weight.
The on-site resolvent acts at fixed separation, with energy 2m above
the Coulomb-weighted radial operator. -/
structure NeutralBlocks (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : CellBasis) (m κ : ℝ) where
  U : ℝ → H →L[ℂ] H
  vacuum : H
  pair : H
  projection : H →L[ℂ] Lp RadialL2 2 (volume : Measure Spatial)
  unit : ‖vacuum‖ = 1
  orth : ⟪pair,vacuum⟫ = 0
  empty : projection vacuum = 0
  symmetric : ∀ e,IsSelfAdjoint (U e)
  ground : ∀ e, U e vacuum = neutralFrequency⁻¹ • vacuum
  pair_wave : ∀ᵐ z, projection pair z = sqrt (heatDensity κ z) • neutralPreparedMode
  resolvent : ∀ e v, ∀ᵐ z, projection ((U e * U e) v) z =
    pairInverse b z m e (projection v z)
  channel : Submodule ℂ H
  closed : IsClosed (channel : Set H)
  constant : pair ∈ channel
  invariant : ∀ e, ∀ v ∈ channel, (U e * U e) v ∈ channel

namespace NeutralBlocks
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {b : CellBasis} {m κ : ℝ} (D : NeutralBlocks H b m κ)

/-- The zero-photon one-pair component of the physical Wilson creation
column is fixed. The orthogonal photon excitations and every matrix
element off the vacuum row and column can be arbitrary. -/
structure Other where
  photon : ℝ → H
  no_vacuum : ∀ e, ⟪D.vacuum,photon e⟫ = 0
  excited : ∀ e, ∀ v ∈ D.channel, ⟪v,photon e⟫ = 0
  rest : ℝ → H →L[ℂ] H
  symmetric : ∀ e,IsSelfAdjoint (rest e)
  empty : ∀ e, rest e D.vacuum = 0

variable (hk : 0 < κ) (W : D.Other)
include hk W in
theorem column_exists (e : ℝ) :
    ∃ w : H, ⟪D.vacuum,w⟫ = 0 ∧ ∀ v ∈ D.channel,
      ⟪v,w⟫ = ∫ z, ⟪(sqrt (heatDensity κ z))⁻¹ • D.projection v z,
        neutralEndpointColumn b κ e z⟫ := by
  obtain ⟨w,hw⟩ := neutral_gaussian_creation D.projection b hk e
  refine ⟨w + W.photon e,?_,?_⟩
  · rw [inner_add_right,W.no_vacuum,add_zero,(hw D.vacuum).2,D.empty]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (E:=RadialL2) (p:=2) (μ:=(volume : Measure Spatial))] with z hz
    rw [hz]
    simp
  · intro v hv
    rw [inner_add_right,W.excited e v hv,add_zero,(hw v).2]

def creation (hk : 0 < κ) (W : D.Other) (e : ℝ) :=
  (D.column_exists hk W e).choose

def half (hk : 0 < κ) (W : D.Other) (e : ℝ) :=
  (innerSL ℂ (D.U e D.vacuum)).smulRight (D.U e (D.creation hk W e))

def interaction (hk : 0 < κ) (W : D.Other) (e : ℝ) :=
  D.half hk W e + star (D.half hk W e) + W.rest e

theorem form_column (hk : 0 < κ) (W : D.Other) (e : ℝ) :
    D.interaction hk W e D.vacuum = neutralFrequency⁻¹ • D.U e (D.creation hk W e) := by
  have hw : ⟪D.vacuum,D.creation hk W e⟫ = 0 := (D.column_exists hk W e).choose_spec.1
  have he : ⟪D.U e (D.creation hk W e),D.vacuum⟫ = 0 := by
    refine ((D.symmetric e).isSymmetric _ _).trans ?_
    change ⟪D.creation hk W e,D.U e D.vacuum⟫ = _
    rw [D.ground,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_real_right,
      ←inner_conj_symm,hw,map_zero,smul_zero]
  have ha : star (D.half hk W e) D.vacuum = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right,half,ContinuousLinearMap.smulRight_apply,
      inner_smul_left,he,mul_zero,inner_zero_right]
  rw [interaction,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,ha,W.empty,
    add_zero,add_zero,half,ContinuousLinearMap.smulRight_apply]
  change ⟪D.U e D.vacuum,D.vacuum⟫ • _ = _
  rw [D.ground,RCLike.real_smul_eq_coe_smul (K:=ℂ) _ D.vacuum,
    inner_smul_real_left,inner_self_eq_norm_sq_to_K,D.unit]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) _ (D.U e (D.creation hk W e))]
  simp

def chart (hk : 0 < κ) (W : D.Other) : NeutralChart H b m κ where
  U := D.U
  B := D.interaction hk W
  vacuum := D.vacuum
  pair := D.pair
  column := D.creation hk W
  projection := D.projection
  envelope := fun z => sqrt (heatDensity κ z)
  positive := (neutral_gaussian_lifting b hk).1
  unit := D.unit
  orth := D.orth
  symmetricU := D.symmetric
  symmetricB e := by
    apply IsSelfAdjoint.add _ (W.symmetric e)
    rw [IsSelfAdjoint,star_add,star_star,add_comm]
  ground := D.ground
  pair_wave := D.pair_wave
  resolvent := D.resolvent
  channel := D.channel
  closed := D.closed
  constant := D.constant
  invariant := D.invariant
  creation e := (D.column_exists hk W e).choose_spec.2
  form e x := by
    rw [D.form_column hk W,RCLike.real_smul_eq_coe_smul (K:=ℂ) _ (D.U e _),inner_smul_real_right]
    exact congrArg (neutralFrequency⁻¹ • ·) ((D.symmetric e).isSymmetric x _).symm

/-- For the specified free blocks the interaction is constructed from
the measured creation column, its adjoint and all remaining blocks.
The coordinate data contain neither a hopping derivative nor an
estimate on the electrical coefficients. -/
theorem electric_twentieth [Nontrivial H] {T : ℝ} (ht : 0<T) (hk : 0<κ) (hm : 0<m)
    (W : D.Other) :
    let A := D.chart hk W
    let μ := neutralContinuousHopLaw m κ ht
    let X := @cellTimedCost T b
    let L := fun u : ℝ => ∫ p, exp (-(u * X p)) ∂μ
    let P := fun e : ℝ => slabMass m T * UV.NeutralTipCharge.chargeMomentPolynomial μ X (e^2)
    let c := exp (-T*neutralFrequency^2)
    let F := fun e => -(deriv (fun g => ⟪D.pair,A.slab T e g⟫) 0).re
    let G := fun e => -(deriv (fun g => ⟪D.pair,A.slab T e g⟫ / ⟪D.vacuum,A.slab T e g⟫) 0).re
    (∀ e, F e = c * (slabMass m T * L (e^2)) ∧ G e = slabMass m T * L (e^2)) ∧
    (∀ n : ℕ, n ≤ 9 → iteratedDerivWithin n L (Ici 0) 0 = (-1:ℝ)^n * ∫ p, X p^n ∂μ) ∧
    Tendsto (fun e => (F e-c*P e)/e^20) (𝓝[>] 0) atTop ∧
    Tendsto (fun e => (G e-P e)/e^20) (𝓝[>] 0) atTop :=
  (D.chart hk W).physical_neutral_threshold ht hk hm

end NeutralBlocks
end UV.OpticalPairVolume
