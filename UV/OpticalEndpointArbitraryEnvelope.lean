import UV.OpticalEndpointArbitrarySquare
import UV.OpticalEndpointArbitraryInvoice

/-! The full determinant, without a trace-series truncation, costs one exponential of the moving radial occupation. -/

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


open AllStrength UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator

variable {I:Type} [DecidableEq I] [Countable I] (b:M.CarrierBasis I)

theorem complete_envelope :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→∀ A:Flux,∀ e:ℝ,
      ‖M.movingDet b p A e‖≤exp (C*M.B p) := by
  obtain ⟨D,d,h⟩:=M.row_invoice
  let C:=M.slab.real univ*M.meshLaw.real univ*D
  refine ⟨C,mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) d,
    fun p hp A e=>?_⟩
  let K:=M.movingBackground p A e
  have c (i:Bool) : squareCost (M.spaceTime M.meshLaw) (M.fullEdge K.toEntry i)≤C*M.B p :=
    M.edge_square K M.meshLaw p (h p hp A e) i
  have a:=minor_budget (M.spaceTime M.meshLaw) b (M.fullEdge K.toEntry true) (M.fullEdge K.toEntry false)
  rw [←Complex.norm_real,movingDet,←M.slab_real]
  exact a.trans (exp_le_exp.mpr (by linarith [c false,c true]))

end Model

end UV.OpticalMoment
