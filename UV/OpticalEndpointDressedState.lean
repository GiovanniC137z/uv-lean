import UV.OpticalEndpointDressedSector

/-! The angular barrier decreases the entire radial bill. The prepared measure uses the true sector amplitude, including its time clock. -/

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


def angularState (j:ℤ) {v w:RadialL2} (hv:v≠0) (hw:w≠0):M.SlabState where
  ρ:=M.angularSlab j v w
  finite:=⟨(M.angular_le j v w univ).trans_lt (M.neutral_finite v w).measure_univ_lt_top⟩
  live:=M.angular_live j hv hw
  wall:=(withDensity_absolutelyContinuous ..).ae_le M.good
  paid P A:=(lintegral_mono' (M.angular_le j v w) le_rfl).trans_lt (M.neutral_paid v w P A)

theorem angular_physical (j:ℤ) {v w:RadialEnd} (hv:PositiveEnd v) (hw:PositiveEnd w):
    M.angularSlab j (scaledEnd v) (scaledEnd w)=
      M.law.withDensity (fun p=>ENNReal.ofReal (M.external (scaledEnd v) (scaledEnd w) j p).re):=by
  apply withDensity_congr_ae
  filter_upwards [M.physical_positive hv 0,M.physical_positive hw M.T] with p a b
  rw [angularEnds,angularEnds_nn,external,a,b,Complex.conj_ofReal,←Complex.ofReal_mul,
    ←Complex.ofReal_mul,Complex.ofReal_re]
  congr 1
  ring

theorem angular_budget (P:Power) (A:ℝ):
    ∃ D:ℝ,0≤D ∧ ∀ (j:ℤ) (v w:RadialEnd),
      (∫⁻ p,ENNReal.ofReal (exp (A*M.B p))*M.pay P p
          ∂M.angularSlab j (scaledEnd v) (scaledEnd w))≤
        ENNReal.ofReal (‖v‖*(D*‖w‖)):=by
  obtain ⟨D,d,h⟩:=M.neutral_price P A
  refine ⟨D,d,fun j v w=>?_⟩
  have u:=h (scaledEnd v) (scaledEnd w)
  rw [scaled_end_norm,scaled_end_norm] at u
  exact le_trans (lintegral_mono' (M.angular_le j _ _) le_rfl) u


end Model

end UV.OpticalMoment
