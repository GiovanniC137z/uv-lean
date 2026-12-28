import UV.OpticalEndpointOrderedResult

/-! Ordered electromagnetic graphs for the physical charged depth. No independent depth samples, smoothing of the trajectory or spatial box symmetry are assumed. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping SlabOrder

theorem physical_moving_ordered (hb:M.E.b=0) (small:2*|M.g|<M.m) (j:Gap.Sector) :
    let a:=Hopping.free j
    let f:=freeProfile a
    let U:=M.unscaled
    let R:=U.groundSlab f
    (∃ I:Type,Countable I ∧ Nonempty (HilbertBasis I ℝ NoiseSpace)) ∧
    (∀ t∈Icc (0:ℝ) M.T,R.ρ.map (fun p=>p.val t)=
      radialMeasure.withDensity (fun r=>ENNReal.ofReal (a.u r^2))) ∧
    (∀ p:U.Path,∀ t∈Icc (0:ℝ) M.T,U.lapseAt p t^2=M.κ*p.val t ∧
      U.aperture p t=p.val t ∧ ∀ k,U.fixedSymbol p k t=
        (M.g*exp (-(M.κ*p.val t)*‖M.momentum k‖^2):ℝ)) ∧
    U.orderedClaims R small := by
  intro a f U R
  refine ⟨has_noise_basis,fun t h=>(U.stationary_marginal f h).trans f.marginal_eq,?_,
    U.ordered_complete hb R small⟩
  intro p t h
  have d:=M.unscaled_data p h 0
  refine ⟨?_,d.2.1,fun k=>(U.fixedSymbol_actual p k hb rfl h).trans (M.scalar_symbol hb p k h)⟩
  rw [lapseAt,U.clip_self h,U.spread_sq]
  exact d.1

end Model

end UV.OpticalMoment
