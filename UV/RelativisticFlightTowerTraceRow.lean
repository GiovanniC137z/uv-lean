import UV.RelativisticFlightTowerEnd
import UV.RelativisticFlightTowerBasis
import UV.RelativisticFlightTowerRate

/-! Each physical exit row contributes one copy of its summable atom weight. This gives absolute nuclear summability even though the boundary energies are unbounded. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Hop
variable (D:Hop) (M:Model) (x:S)

variable (K:Entry State)
theorem exit_row (i:State):
    ((D.rates M x).depart K D.C.ν).adjoint (D.C.basis i)=
    (D.C.w i:ℂ) • SlabKernel.row (M.spaceTime D.C.ν) ((D.rates M x).fullEdge K false) (M.T,i):=by
  apply ext_inner_right ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left,D.C.coe_basis,D.C.read,
    D.C.all_levels ((D.rates M x).depart_rep K D.C.ν f) i,inner_smul_left,Complex.conj_ofReal,row_pair]
  rfl

theorem exit_nuclear:Summable (fun i=>‖((D.rates M x).depart K D.C.ν).adjoint (D.C.basis i)‖):=by
  let μ:=M.spaceTime D.C.ν
  let c:=memLp_const (μ:=μ) (p:=2) (1:ℂ)
  let o:=c.toLp _
  refine (D.C.finite.mul_right (K.C*‖o‖)).of_nonneg_of_le (fun _=>norm_nonneg _) fun i=>?_
  rw [D.exit_row M x K i,norm_smul,Complex.norm_real,Real.norm_of_nonneg (D.C.w_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (D.C.w_pos _).le
  let F:=(D.rates M x).fullEdge K false
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [row_coe μ F (M.T,i),c.coeFn_toLp] with z hz e
  rw [hz,show o z=1 from e,Complex.norm_conj,norm_one,mul_one]
  exact F.bounded _ _

end Hop
end Tower
end Model
end UV.OpticalMoment
