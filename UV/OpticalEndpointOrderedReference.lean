import UV.OpticalEndpointOrderedGauge

/-! The common zero-charge normalization is independent of every field realisation. -/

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


def noField : Flux where
  dose _ _:=0
  m _:=measurable_const
  rev _ _ _ _:= (neg_zero (G:=ℝ)).symm

def background (p:M.Path) := M.realPartition p noField 0

theorem partition_zero (p:M.Path) (A:Flux) :
    M.realPartition p A 0=M.background p := by
  have h (a:Address) : M.allImages p A 0 a=M.allImages p noField 0 a := by
    simp [allImages,oneImage]
  simp only [background,realPartition,orderedDet,orderedLog,orderedCycle,orderedWord,
    edgeValue,stepSpace,h]

theorem background_m (small:2*|M.g|<M.m) : Measurable M.background :=
  M.partition_m (p:=id) small measurable_id (constant_flux noField) measurable_const

theorem background_pos (p:M.Path) (h:M.inside p) : 0<M.background p :=
  M.partition_pos p h _ _

end Model

end UV.OpticalMoment
