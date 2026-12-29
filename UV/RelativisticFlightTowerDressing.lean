import UV.RelativisticFlightTowerPrice
import UV.RelativisticFlightTowerResolvent

/-! Dressing acts by the actual block inverse at the translated momentum and does not consume any extra Fourier ends. -/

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

variable {P:Fee n} {x:Shot n→D.Film M} {L:Shot n→Op M D}
    (i j:Bool) {y:Modes Photon n→Site} (e:Measurable y)

def refill (y:Modes Photon n→Site) (p:Shot n):Op M D:=block M D i j (p.2+y p.1)

theorem refill_cap (u:Modes Photon n) (a:ℝ) (k:Site):
    ‖refill M D i j y (u,k)‖ₑ≤ invoice M (fixedFee M D) a u:=by
  rw [invoice,fixedFee,Fee.flat,←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (block_cost M D i j _)

include e
theorem refill_m:Action (refill M D i j y):=by
  intro v
  apply from_coordinates (D.film M)
  intro l
  exact (measurable_of_countable fun k=>⟪D.film M l,block M D i j k v⟫).comp
    (measurable_snd.add (e.comp measurable_fst))

theorem refill_slot (a:SceneEdge M D P L):
    SceneEdge M D ((fixedFee M D).join P) (fun p=>refill M D i j y p*L p):=by
  refine ⟨(refill_m M D i j e).mul (D.film M) a.m,fun u t h w=>?_⟩
  obtain ⟨f,b,c⟩:=a.hs u t h (Fee.both w).2
  rw [invoice_join]
  exact ⟨_,b.times _,fun k=>((c k).left (D.film M) (refill M D i j y (u,k))).mono _ (mul_le_mul' (refill_cap M D i j (y:=y) u t k) le_rfl)⟩

theorem refill_column (a:SceneTip M D P x):
    SceneTip M D ((fixedFee M D).join P) (fun p=>refill M D i j y p (x p)):=by
  refine ⟨(refill_m M D i j e).act (D.film M) a.m,fun u t h w=>?_⟩
  rw [invoice_join]
  apply le_trans _ ((a.mass u t h (Fee.both w).2).times (invoice M (fixedFee M D) t u))
  apply ENNReal.tsum_le_tsum
  intro k
  apply ENNReal.pow_le_pow_left
  apply le_trans _ (mul_le_mul' (refill_cap M D i j (y:=y) u t k) le_rfl)
  change ‖refill M D i j y (u,k) (x (u,k))‖ₑ≤_
  rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,
    ←ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm ..)

end Visits
end Tower
end Model
end UV.OpticalMoment
