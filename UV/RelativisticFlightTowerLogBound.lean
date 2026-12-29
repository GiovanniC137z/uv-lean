import UV.RelativisticFlightTowerJensen
import UV.RelativisticFlightTowerPressure
import UV.RelativisticFlightTowerIdentity

/-! The logarithm bound uses the squared Hilbert–Schmidt norm of the physical pair operator, summed on the entire normalized channel basis. -/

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

theorem slab_cost:
    M.chargeCost (D.pair x) D.C.ν=M.T*(∑' i,‖D.bare x (D.C.basis i)‖^2):=by
  have e:∀ t,blockBill (D.pair x) D.C.ν t=blockBill (D.pair x) D.C.ν 0:=fun _=>rfl
  unfold chargeCost
  rw [show blockBill (D.pair x) D.C.ν=(fun _=>blockBill (D.pair x) D.C.ν 0)
    from funext e,integral_const,smul_eq_mul,M.slab_volume,bare,square_columns]
  rfl

theorem logarithm:
    0≤D.freeLog M x ∧ D.freeLog M x≤M.T^2*(∑' i,‖D.bare x (D.C.basis i)‖^2):=by
  refine ⟨Real.log_nonneg (D.lower M x),?_⟩
  have y:‖(D.terms M x).det‖≤exp (M.slab.real univ*M.chargeCost (D.pair x) D.C.ν):=
    (D.rates M x).off_det ..
  rw [D.zreal,Complex.norm_real,Real.norm_of_nonneg (D.zpos M x).le,M.slab_volume,
    D.slab_cost,←mul_assoc,←sq] at y
  exact (Real.log_le_iff_le_exp (D.zpos M x)).mpr y

end Hop
end Tower
end Model
end UV.OpticalMoment
