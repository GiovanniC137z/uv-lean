import UV.RelativisticFlightSeaPrice
import UV.RelativisticFlightSeaResolvent

/-! Bounds for the actual four Schur blocks acting on a differentiated slot or on a marked free terminal column. The dressing depends on both the retained site and the shared polar path. -/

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
variable (D:PairSpecies d)

variable {P:M.Ticket n} {x:M.Shot n→M.film d} {L:M.Shot n→M.scene d}
    (i j:Bool) {y:M.Trial n→Site} (e:Measurable y)

def refill (y:M.Trial n→Site) (p:M.Shot n):M.scene d:=
  M.seaBlock D i j p.1.1 (p.2+y p.1)

theorem refill_cap (u:M.Trial n) (h:M.ready u) (k:Site):
    ‖M.refill D i j y (u,k)‖ₑ≤M.invoice (M.inverseFee D n) u h:=by
  rw [invoice,inverseFee,M.amount_scale,←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (M.seaBlock_cost D i j _ h.1 _)

include e
theorem refill_m:Action (M.refill D i j y):=
  (M.seaBlock_m D i j).compose (g:=fun p:M.Shot n=>(p.1.1,p.2+y p.1)) (measurable_fst.fst.prodMk (measurable_snd.add
    (e.comp measurable_fst)))

theorem refill_slot (a:M.SceneEdge d P L):
    M.SceneEdge d ((M.inverseFee D n).join P) (fun p=>M.refill D i j y p*L p):=by
  refine ⟨(M.refill_m D i j e).mul (M.filmBasis d) a.m,fun u h=>?_⟩
  obtain ⟨f,b,c⟩:=a.hs u h
  rw [M.invoice_join]
  exact ⟨_,b.times _,fun k=>((c k).left (M.filmBasis d) (M.refill D i j y (u,k))).mono _ (mul_le_mul' (M.refill_cap D i j (y:=y) u h k) le_rfl)⟩

theorem refill_column (a:M.SceneTip d P x):
    M.SceneTip d ((M.inverseFee D n).join P) (fun p=>M.refill D i j y p (x p)):=by
  refine ⟨(M.refill_m D i j e).act (M.filmBasis d) a.m,fun u h=>?_⟩
  rw [M.invoice_join]
  apply le_trans _ ((a.mass u h).times (M.invoice (M.inverseFee D n) u h))
  apply ENNReal.tsum_le_tsum
  intro k
  apply ENNReal.pow_le_pow_left
  apply le_trans _ (mul_le_mul' (M.refill_cap D i j (y:=y) u h k) le_rfl)
  change ‖M.refill D i j y (u,k) (x (u,k))‖ₑ≤_
  rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,
    ←ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm ..)

end Model

end UV.OpticalMoment
