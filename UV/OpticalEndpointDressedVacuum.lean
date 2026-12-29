import UV.OpticalEndpointArbitraryEnvelope
import UV.OpticalEndpointOrderedGauge
import UV.OpticalEndpointInteriorState

/-! The real determinant has a strictly positive and finite expectation against any positive prepared slab at every real electric charge and hopping strength. -/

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


open UV.SlabPhoton
variable {I:Type} [DecidableEq I] [Countable I] (b:M.CarrierBasis I)
theorem sector_maxwell (R:M.SlabState) {J:Type} [Countable J]
    (d:HilbertBasis J ℝ NoiseSpace) (e:ℝ):
    let Z:=fun x:M.Path × (J→ℝ)=>M.movingDet b x.1 (M.gauge d x) e
    Integrable Z (R.ρ.prod (white J)) ∧ 0<∫ x,Z x ∂R.ρ.prod (white J):=by
  intro Z
  obtain ⟨C,_,a⟩:=M.complete_envelope b
  have k:(∫⁻ p,ENNReal.ofReal (exp (C*M.B p)) ∂R.ρ)<⊤:=by
    simpa only [M.pay_one,mul_one] using R.paid Power.unit C
  have i:Integrable Z (R.ρ.prod (white J)):=by
    refine ⟨(M.movingDet_meas b measurable_fst (M.gauge_m d) measurable_const).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (lintegral_prod_le _).trans_lt (lt_of_le_of_lt (lintegral_mono_ae ?_) k)
    filter_upwards [R.wall] with p hp
    conv_rhs=>rw [←mul_one (ENNReal.ofReal _),←measure_univ (μ:=white J),←lintegral_const]
    exact lintegral_mono (fun ξ=>ENNReal.ofReal_le_ofReal (a p hp (M.gauge d (p,ξ)) e))
  have z:∀ x,0<Z x:=fun _=>M.movingDet_pos b _ _ _
  refine ⟨i,(integral_pos_iff_support_of_nonneg (fun x=>(z x).le) i).mpr ?_⟩
  rw [show Function.support Z=Set.univ from Set.eq_univ_of_forall (fun x=>(z x).ne'),
    ←univ_prod_univ,Measure.prod_prod,measure_univ (μ:=white J),mul_one]
  exact R.live


end Model

end UV.OpticalMoment
