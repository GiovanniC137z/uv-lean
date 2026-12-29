import UV.OpticalEndpointOrderedState
import UV.OpticalEndpointHopTapeIntegral
import UV.OpticalEndpointGraphs

/-! Absolute integration of the ordered graph before any cancellation. All charged and photon variables are included in the integral against one radial state. -/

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


variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n:ℕ} {l r:List (Fin n)} {ν:Measure Y} [SFinite ν]
    (R:M.SlabState) (small:2*|M.g|<M.m)
def emptyFactor (q:M.Path × X) : ℂ := (M.background q.1:ℂ)

include small in
theorem emptyFactor_m : Measurable (M.emptyFactor (X:=X)) :=
  Complex.measurable_ofReal.comp ((M.background_m small).comp measurable_fst)

include small in
theorem ordered_joint {F:M.Base X n × Y→ℂ} (d:M.Graph X n l r ν F)
    (u:exactList l) (z:exactList r) (μ:Measure X) [IsFiniteMeasure μ] :
    Integrable (M.integrand M.emptyFactor F) (R.ρ.prod (μ.prod (carriers n ν))) := by
  have h:=M.graph_rule d
  obtain ⟨P,b⟩:=M.charged_cost h u z
  obtain ⟨C,_,w⟩:=M.partition_b small
  refine ⟨(M.integrand_m (M.emptyFactor_m small) h.1).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (lintegral_prod_le _).trans_lt ?_
  have j:=ENNReal.mul_lt_top (R.paid P C) (measure_lt_top μ univ)
  rw [←lintegral_mul_const' _ _ (measure_ne_top μ univ)] at j
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) j
  filter_upwards [R.wall] with p hp
  refine (lintegral_prod_le _).trans ?_
  rw [←lintegral_const]
  apply lintegral_mono
  intro x
  refine (b M.emptyFactor p hp x).trans (mul_le_mul' ?_ le_rfl)
  rw [←ofReal_norm,emptyFactor,Complex.norm_real]
  exact ENNReal.ofReal_le_ofReal (w p noField 0)

end Model

end UV.OpticalMoment
