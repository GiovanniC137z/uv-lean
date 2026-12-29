import UV.RelativisticFlightTowerRows

/-! Spatial square summation of the exact Hilbert–Schmidt norms. All bounds use the same positive exponent throughout a graph. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}
variable (D:Hop)

namespace Ribbon
variable {M} (A:Ribbon M n)
variable (u:Modes Photon n)

def cost (z:Shot n):=ENNReal.ofReal (√(A.squares D z))
theorem raw_hs (z:Shot n):HS (D.film M) (A.raw D z) (A.cost D z):=by
  rw [HS,cost,←ENNReal.ofReal_pow (sqrt_nonneg _),squares,sq_sqrt (Magnetic.square_nn ..),
    ←square_columns _ (D.film M),ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _)
      (operator_square_columns _ _ _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,raw,le_refl]

variable {a:ℝ} (h:0<a)
include h
theorem row_summed (w:a≤(A.rowFee D).gain) (x:Point):
    summed (fun k=>‖A.out D (u,k) x‖ₑ) (ENNReal.ofReal ((A.rowFee D).due M a u)):=by
  simp only [←ofReal_norm_eq_enorm]
  apply summed.real (Fee.paid ..) (fun _=>norm_nonneg _)
  intro s
  rw [rowFee,Fee.combine,Fee.flat,mul_pow,Real.sq_sqrt (sample_nn ..)]
  exact A.row_bound D u h (Fee.both w).1 x s

theorem cost_summed (w:a≤(A.totalFee D).gain):
    summed (fun k=>A.cost D (u,k)) (ENNReal.ofReal ((A.totalFee D).due M a u)):=by
  have e:0≤(A.totalFee D).due M a u:=Fee.paid ..
  suffices v:∀ s:Finset Site,∑ k∈s,A.squares D (u,k)≤(A.totalFee D).due M a u^2 by
    have t:=summed.finite (u:=fun k=>A.squares D (u,k)) (fun _=>Magnetic.square_nn ..) v
    rw [abs_of_nonneg e] at t
    exact t
  intro s
  rw [totalFee,Fee.combine,Fee.flat,mul_pow,Real.sq_sqrt (whole_nn ..)]
  exact A.total_bound D u h (Fee.both w).1 s

end Ribbon

end Visits
end Tower
end Model
end UV.OpticalMoment
