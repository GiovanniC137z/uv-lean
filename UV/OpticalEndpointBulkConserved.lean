import UV.OpticalEndpointBulkJoint
import UV.OpticalEndpointConnected

/-! The same selection also preserves the absolute sum over conserved angular sectors and arbitrary square-summable L² boundary packets. -/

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
open CircleClock RadialCut
attribute [local instance] RadialCut.lawProb radial_stationary

open UV.FixedShell

namespace Sample
variable {M} (q : M.Sample) (a : Fin q.n→Bool)

def selectedFull := (Measure.count : Measure ℤ).prod
  (M.law.prod (q.fractions.prod ((modesLaw a).prod q.ν)))

theorem selected_le : q.selectedFull a ≤ M.fullLaw q.n q.fractions q.ν := by
  rw [selectedFull,select_modes,Measure.restrict_prod_eq_prod_univ,right_restrict,
    right_restrict,right_restrict]
  exact Measure.restrict_le_self

theorem conserved_bulk (N : ℕ) (φ : M.Phase q.aux) {v w : ℤ→RadialL2}
    (hv : packet v) (hw : packet w) :
    Integrable (M.superposition N φ v w q.F) (q.selectedFull a) :=
  (M.all_channels (M.graph_rule q.incidence) q.pairL q.pairR q.fractions N φ hv hw).mono_measure
    (q.selected_le a)

end Sample

end Model

end UV.OpticalMoment
