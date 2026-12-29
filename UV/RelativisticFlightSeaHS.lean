import UV.RelativisticFlightSeaCash
import UV.RelativisticFlightSeaRows

/-! Translate the squared kernel and endpoint estimates into a single square-summable family of Hilbert–Schmidt bounds, with the lattice momentum still retained. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
namespace Ribbon
variable {M} (A:M.Ribbon n d) (u:M.Trial n) (h:M.ready u)

def cost (z:M.Shot n):=ENNReal.ofReal (√(A.squares z))
theorem raw_hs (z:M.Shot n):HS (M.filmBasis d) (A.raw z) (A.cost z):=by
  rw [HS,cost,←ENNReal.ofReal_pow (sqrt_nonneg _),squares,sq_sqrt (Magnetic.square_nn ..),
    ←square_columns _ (M.filmBasis d),ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _)
      (operator_square_columns _ _ _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,raw,le_refl]

include h
theorem row_summed (x:SpinTime d):
    summed (fun k=>‖A.out (u,k) x‖ₑ) (M.invoice A.rowFee u h):=by
  simp only [invoice,←ofReal_norm_eq_enorm]
  apply summed.real (M.amount_nn ..) (fun _=>norm_nonneg _)
  intro s
  rw [rowFee,M.amount_join,M.amount_scale,mul_pow,Real.sq_sqrt ((M.spin_paid d).2.1 _)]
  exact A.row_bound u h x s

theorem cost_summed:summed (fun k=>A.cost (u,k)) (M.invoice A.totalFee u h):=by
  have e:0≤M.tollOf A.totalFee u h:=M.amount_nn ..
  suffices v:∀ s:Finset Site,∑ k∈s,A.squares (u,k)≤M.tollOf A.totalFee u h^2 by
    have a:=summed.finite (u:=fun k=>A.squares (u,k)) (fun _=>Magnetic.square_nn ..) v
    rw [abs_of_nonneg e] at a
    exact a
  intro s
  rw [tollOf,totalFee,M.amount_join,M.amount_scale,mul_pow,Real.sq_sqrt ((M.volume_paid d).2.1 _)]
  exact A.total_bound u h s
end Ribbon

end Model

end UV.OpticalMoment
