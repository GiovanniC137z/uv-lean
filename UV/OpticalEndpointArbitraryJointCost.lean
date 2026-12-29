import UV.OpticalEndpointArbitraryAverage
import UV.OpticalEndpointOrderedJoint
import UV.OpticalEndpointGapResult

/-! The nonperturbative vacuum at zero electric charge weights all graphs. The charged closure momentum, its independent carrier frequency and every photon variable remain under the same absolute integral. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


variable {I:Type} [DecidableEq I] [Countable I] (b:M.CarrierBasis I)
open UV.FixedShell (Term Coeff)
open UV.FixedShell.Coeff
variable (R:M.SlabState)

def fullWeight {X:Type} (p:M.Path × X) : ℂ := (M.movingDet b p.1 noField 0:ℂ)

theorem fullWeight_m {X:Type} [MeasurableSpace X] : Measurable (M.fullWeight b (X:=X)) :=
  Complex.measurable_ofReal.comp (M.movingDet_meas b measurable_fst (constant_flux noField)
    measurable_const)

def dressedTerm (q:M.Unscaled) : Term where
  base:=M.Input q.aux q.carrier q.n
  μ:=R.ρ.prod (q.fractions.prod (carriers q.n q.ν))
  val:=M.integrand (M.fullWeight b) q.F

theorem dressed_absolute (q:M.Unscaled) :
    (M.dressedTerm b R q).good := by
  have h:=M.graph_rule q.incidence
  obtain ⟨P,d⟩:=M.charged_cost h q.pairL q.pairR
  obtain ⟨C,_,w⟩:=M.complete_envelope b
  change Integrable (M.integrand (M.fullWeight b) q.F)
    (R.ρ.prod (q.fractions.prod (carriers q.n q.ν)))
  refine ⟨(M.integrand_m (M.fullWeight_m b) h.1).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (lintegral_prod_le _).trans_lt ?_
  have j:=ENNReal.mul_lt_top (R.paid P C) (measure_lt_top q.fractions univ)
  rw [←lintegral_mul_const' _ _ (measure_ne_top q.fractions univ)] at j
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) j
  filter_upwards [R.wall] with p hp
  refine (lintegral_prod_le _).trans ?_
  rw [←lintegral_const]
  apply lintegral_mono
  intro x
  refine (d (M.fullWeight b) p hp x).trans (mul_le_mul' ?_ le_rfl)
  rw [←ofReal_norm,fullWeight,Complex.norm_real]
  exact ENNReal.ofReal_le_ofReal (w p hp noField 0)

end Model

end UV.OpticalMoment
