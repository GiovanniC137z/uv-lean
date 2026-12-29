import UV.OpticalEndpointArbitraryResult
import UV.OpticalEndpointDressedVacuum
import UV.OpticalEndpointDressedState

/-! Real-coupling normalization, independent spatial sections, arbitrary fixed hopping and absolute electric coefficients in every angular sector of the quartic model. -/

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


open AllStrength SlabKernel UV.SlabPhoton Hopping
open UV.FixedShell.Coeff
variable {I:Type} [DecidableEq I] [Countable I] (b:M.CarrierBasis I)
theorem prepared_dressed (R:M.SlabState):M.arbitraryClaims b R:=by
  refine ⟨fun _ _ d e=>M.sector_maxwell b R d e,
    fun J _ d=>M.zero_charge_average b _ (white J) (M.gauge d),?_,
    M.dressed_absolute b _,M.dressed_connected b _⟩
  intro p A e K D
  have eq:D.det=(M.movingDet b p A e:ℂ):=M.slab_real K _ b
  refine ⟨M.slab_live K _ b,eq,M.movingDet_pos b p A e,?_⟩
  intro J _ d U V
  rw [eq]
  exact M.slab_sections K _ b d

theorem dressed_optical (j:ℤ) {v w:RadialEnd}
    (pv:PositiveEnd v) (pw:PositiveEnd w) (hv:v≠0) (hw:w≠0):
    let U:=M.placed 0
    let R:=U.angularState j (scaled_ne hv) (scaled_ne hw)
    (∃ J:Type,Countable J ∧ Nonempty (HilbertBasis J ℝ NoiseSpace)) ∧
    (∃ L:Type,Countable L ∧ Nonempty (U.CarrierBasis L)) ∧
    R.ρ=U.law.withDensity (fun p=>ENNReal.ofReal
      (U.external (scaledEnd v) (scaledEnd w) j p).re) ∧
    (∀ p:U.Path,∀ t∈Icc (0:ℝ) M.T,U.lapseAt p t^2=M.κ*p.val t^M.E.α ∧
      U.aperture p t=M.a*p.val t^M.E.γ) ∧
    (∀ (L:Type) [DecidableEq L] [Countable L] (c:U.CarrierBasis L),U.arbitraryClaims c R):=by
  intro U R
  refine ⟨SlabOrder.has_noise_basis,U.has_carrier_basis,U.angular_physical _ pv pw,
    fun p t h=>?_,fun _ _ _ c=>U.prepared_dressed c R⟩
  obtain ⟨a,b,_⟩:=U.neutral_lapse p h
  exact ⟨a,b⟩


end Model

end UV.OpticalMoment
