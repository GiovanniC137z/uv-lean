import UV.OpticalEndpointBundleStatic
import UV.OpticalEndpointBundleInitial
import UV.OpticalEndpointArbitraryBasis
import UV.OpticalEndpointBundleProbes

/-! A convenient countable carrier basis on each subinterval. The vacuum determinant is independent of this choice. -/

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


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

variable (S:Static)

abbrev defaultModes := M.has_carrier_basis.choose
instance modes_count : Countable M.defaultModes:=M.has_carrier_basis.choose_spec.1
def defaultBasis : M.CarrierBasis M.defaultModes := Classical.choice M.has_carrier_basis.choose_spec.2

def flatDet (q:M.History) (w:Rotor.Cell) :=
  (M.offTerms (M.flatEntry S q w) M.meshLaw M.defaultBasis).det

theorem flat_basis {I:Type} [DecidableEq I] (b:M.CarrierBasis I) (q:M.History) (w:Rotor.Cell) :
    (M.offTerms (M.flatEntry S q w) M.meshLaw b).det=M.flatDet S q w := by
  apply Terms.ext_det
  rw [M.off_op,M.off_op]

theorem flat_family : Family (fun z:M.History × Rotor.Cell=>M.flatEntry S z.1 z.2) := by
  have m:Measurable (fun z:M.History × Rotor.Cell=>M.baseTrial z.1 z.2):=by
    unfold baseTrial
    exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  exact (M.baseData S 0).initial_m.comp m

theorem flatDet_m : Measurable (Function.uncurry (M.flatDet S)) :=
  M.family_det M.meshLaw M.defaultBasis (M.flat_family S)

end Model

end UV.OpticalMoment
