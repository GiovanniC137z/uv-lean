import UV.RelativisticFlightSeaIncoming

/-! Open-chain terminal columns retain the full ℓ² boundary packet, even when its momentum is translated by the photon modes. -/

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

namespace Transit
variable {M} (F:M.Transit n) (a:FlightProbe)
def picked (s:M.Trial n→ℝ) (i:Fin d) (p:M.Shot n):M.film d:=
  a.amp p.2 • F.inboundSlot p (s p.1) i

theorem picked_paid {s:M.Trial n→ℝ} (b:Measurable s) (i:Fin d):
    M.SceneTip d ((F.columnFee d).join (M.singleProbe a)) (F.picked a s i):=by
  refine ⟨((measurable_of_countable a.amp).comp measurable_snd).stronglyMeasurable.smul
    (F.inbound_m b i),fun u h=>?_⟩
  rw [M.invoice_join]
  have w:summed (fun k=>‖a.amp k‖ₑ) (M.invoice (M.singleProbe a) u h):=by
    rw [invoice,singleProbe,M.amount_fixed];exact a.square
  apply le_trans _ (w.times (M.invoice (F.columnFee d) u h))
  apply ENNReal.tsum_le_tsum
  intro k
  apply ENNReal.pow_le_pow_left
  change ‖F.picked a s i (u,k)‖ₑ≤M.invoice (F.columnFee d) u h*‖a.amp k‖ₑ
  rw [picked,←ofReal_norm_eq_enorm,norm_smul,ENNReal.ofReal_mul (norm_nonneg _),
    ofReal_norm_eq_enorm,ofReal_norm_eq_enorm,mul_comm]
  exact mul_le_mul' (F.column_bound (u,k) h _ _) le_rfl
end Transit

end Model

end UV.OpticalMoment
