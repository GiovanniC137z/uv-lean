import UV.RelativisticFlightHeatSum
import UV.RelativisticFlightPieces

/-! One charged trace momentum is paid by a single distinguished heat hop. This estimate is independent of the translates from all Wilson marks and all other vertices. -/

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
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q:M.Ticket n} {F:M.Trial n→X→ℂ} {G:M.Trial n→Y→ℂ}

namespace HeatHop
variable {M} (A:M.HeatHop n)
def timeTicket : M.Ticket n:=
  ((Ticket.fixed A.cost A.cost_nn).join A.paid).join (.scale _ M.B_afford)
def traceTicket : M.Ticket n:=
  A.timeTicket.join (.fixed M.anchorConstant M.anchorConstant_nn)

theorem time_value (u:M.Trial n) (h:M.ready u):
    M.invoice A.timeTicket u h=ENNReal.ofReal A.cost * M.invoice A.paid u h *
      ENNReal.ofReal (M.B u.1.1):=by
  rw [timeTicket,M.invoice_join,M.invoice_join]
  simp only [invoice,M.amount_fixed,M.amount_scale]

theorem trace_value (u:M.Trial n) (h:M.ready u):
    M.invoice A.traceTicket u h=ENNReal.ofReal A.cost * M.invoice A.paid u h *
      ENNReal.ofReal M.anchorConstant*ENNReal.ofReal (M.B u.1.1):=by
  rw [traceTicket,M.invoice_join,A.time_value,mul_right_comm]
  simp only [invoice,M.amount_fixed]

theorem local_fee (u:M.Trial n) (h:M.ready u) {t:ℝ} (ht:t∈Icc 0 M.T) (x:S) (v:A.Fractions):
    ‖A.raw u.1 u.2.2 t x v‖ₑ≤ENNReal.ofReal A.cost*M.invoice A.paid u h*
      ENNReal.ofReal (M.demand u.1.1 t):=by
  rw [←ofReal_norm_eq_enorm]
  refine (ENNReal.ofReal_le_ofReal (A.raw_bound _ _ h.1 h.2 ht x v)).trans ?_
  rw [mul_right_comm,ENNReal.ofReal_mul (mul_nonneg A.cost_nn (M.amount_nn ..)),
    ENNReal.ofReal_mul A.cost_nn]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    ((M.local_bound ..).trans (M.loss_le (M.inside_point h.1 ht))))

theorem trace_fee (u:M.Trial n) (h:M.ready u) {t:ℝ} (ht:t∈Icc 0 M.T) (y:S) (v:A.Fractions):
    (∫⁻ k,‖A.raw u.1 u.2.2 t (M.momentum k+y) v‖ₑ ∂Measure.count)≤
      ENNReal.ofReal A.cost*M.invoice A.paid u h*ENNReal.ofReal M.anchorConstant*
      ENNReal.ofReal (M.demand u.1.1 t):=by
  rw [mul_assoc _ (ENNReal.ofReal M.anchorConstant),←ENNReal.ofReal_mul M.anchorConstant_nn]
  refine le_trans ?_ (mul_le_mul' le_rfl (M.anchor_sum (M.inside_point h.1 ht)
    (y+A.delta u.2.2 v)))
  rw [←lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (M.invoice_finite _ u h))]
  apply lintegral_mono
  intro k
  dsimp only
  rw [←ofReal_norm_eq_enorm]
  refine (ENNReal.ofReal_le_ofReal (A.raw_bound _ _ h.1 h.2 ht _ v)).trans_eq ?_
  rw [mul_right_comm,add_assoc,ENNReal.ofReal_mul (mul_nonneg A.cost_nn (M.amount_nn ..)),
    ENNReal.ofReal_mul A.cost_nn]
  rfl
end HeatHop

end Model

end UV.OpticalMoment
