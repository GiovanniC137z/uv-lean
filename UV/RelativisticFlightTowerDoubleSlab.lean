import UV.RelativisticFlightTowerDirection
import UV.RelativisticFlightTowerStitch
import UV.RelativisticFlightTowerTraceRow
import UV.RelativisticFlightTowerDual
import UV.RelativisticFlightTowerRouteCut
import UV.RelativisticFlightTowerRelay
import UV.RelativisticFlightTowerGram

/-! Reflection gives a product of the two half-slab amplitudes and a diagonal Gram determinant. Here the boundary rates have no common upper bound. -/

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

def port:=(D.rates M x).relay (D.pair x) D.C.ν (D.film M)

theorem doubled:
    (D.terms M x).det=(D.terms M.half x).det*conj (D.terms M.half x).det*
      mixed D.C.basis (D.port M.half x) (D.port M.half x):=by
  let H:=D.rates M.half x
  let K:=D.pair x
  let μ:=D.C.ν
  let c:=D.film M.half
  let A:=H.offTerms K μ c
  let B:=H.retTerms K.dagger μ c
  let Q:=H.retTerms K μ c
  let Y:=D.port M.half x
  have y:=H.relay_square K μ c D.C.basis
  have a (i:Bool):M.halved K i K:=fun _ _ _ _=>rfl
  change (D.terms M x).det=A.det*conj A.det*mixed D.C.basis Y Y
  have w:B.det=conj A.det:=H.det_dual ..
  rw [←w,←bridge_det D.C.basis Y Y y y]
  apply Factor.gluing (M.bisector μ) A B (D.terms M x) (H.fwd K μ) (H.bwd K μ)
    (H.inlet μ) (H.depart K μ) (H.depart K.dagger μ) Q _ D.C.basis
    (H.off_live K μ c) (H.ret_live K.dagger μ c) (H.ret_live K μ c)
    (D.exit_nuclear M.half x K) _ _
    ((D.rates M x).schur_cut K μ K K (D.film M) (a false) (a true) c)
  · intro z
    rw [bridge_op,show Y.adjoint=H.relay K.dagger μ c from H.relay_adjoint K μ c]
    rfl
  · intro z
    exact DFunLike.congr_fun (H.off_op K μ c) z
  intro z
  exact DFunLike.congr_fun (H.ret_op K μ c) z

theorem twice:D.Z M.half x^2≤D.Z M x:=by
  have t:=D.doubled M x
  rw [D.zreal,D.zreal,Complex.conj_ofReal,←Complex.ofReal_mul,←sq] at t
  have g:=congrArg Complex.re t
  rw [Complex.ofReal_re,Complex.re_ofReal_mul] at g
  rw [g]
  exact le_mul_of_one_le_right (sq_nonneg _)
    (mixed_one D.C.basis (D.port M.half x) ((D.rates M.half x).relay_square (D.pair x) D.C.ν (D.film M.half) D.C.basis))

end Hop
end Tower
end Model
end UV.OpticalMoment
