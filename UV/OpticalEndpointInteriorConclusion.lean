import UV.OpticalEndpointInteriorPackets
import UV.OpticalEndpointInteriorConventions
import UV.OpticalEndpointInteriorUniform

/-! All finite electric orders on the neutral slab. The physical endpoint factors are identified before taking the positive real-charge average. The bound for complex tests uses a separate vacuum. -/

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


open Hopping SlabOrder UV.FixedShell

theorem optical_neutral (hb : M.E.b=0) (small : 2*|M.g|<M.m)
    {v w : RadialEnd} (pv : PositiveEnd v) (pw : PositiveEnd w) (hv : v≠0) (hw : w≠0) :
    let U:=M.placed 0
    let R:=U.neutralState (scaled_ne hv) (scaled_ne hw)
    (∃ I:Type,Countable I ∧ Nonempty (HilbertBasis I ℝ NoiseSpace)) ∧
    R.ρ=U.law.withDensity (fun p => ENNReal.ofReal
      (U.external (scaledEnd v) (scaledEnd w) 0 p).re) ∧
    (∀ p : U.Path, ∀ t∈Icc 0 M.T, U.lapseAt p t^2=M.κ*p.val t^M.E.α ∧
      U.aperture p t=M.a*p.val t^M.E.γ ∧
      ∀ k, U.field p (fun _=>1) k t=
        (M.g*exp (-(M.κ*p.val t^M.E.α)*‖M.momentum k‖^2):ℝ)) ∧
    (∀ q : U.TimeSample, ∃ D : ℝ, 0≤D ∧ ∀ x y : RadialEnd, U.neutralAbsolute x y q ≤
      ENNReal.ofReal (‖x‖*(D*‖y‖))) ∧ U.orderedClaims R small := by
  intro U R
  refine ⟨has_noise_basis,?_,?_,U.neutral_absolute small,U.ordered_complete hb R small⟩
  · apply withDensity_congr_ae
    filter_upwards [U.physical_density pv pw] with p h
    rw [h,Complex.ofReal_re]
    exact (ENNReal.ofReal_toReal (show U.ends (scaledEnd v) (scaledEnd w) p≠⊤ from
      ENNReal.ofReal_ne_top)).symm
  · intro p t ht
    obtain ⟨a,b,c⟩:=U.neutral_lapse p ht
    exact ⟨a,b,fun k=>(U.fixedSymbol_actual p k hb rfl ht).symm.trans (c k)⟩

end Model

end UV.OpticalMoment
