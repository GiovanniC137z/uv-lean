import UV.OpticalEndpointBundleRates

/-! Uniform estimates for the genuine boundary readings and all marked edges. Square-root factors retain exactly one copy of each individual photon amplitude. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical
variable {n:ℕ}
variable (B:M.LiftData n)

variable {V:ℝ} {P:M.Ticket n} {L:M.Trial n→Entry Mesh}
  (l:M.Priced V P L) (u:M.Trial n) (h:M.ready u)

def rawTicket (P:M.Ticket n):M.Ticket n:=
  (.scale (fun p=>sqrt (M.slab.real univ)*M.factorCost p)
    ((M.fixed_afford (sqrt_nonneg _)).mul M.factor_paid) : M.Ticket n).join P
def dressedTicket (P:M.Ticket n):M.Ticket n:=
  (.scale (M.inverseTotal B) (M.inverse_paid B) : M.Ticket n).join (M.rawTicket P)

include l
theorem marked_factor :
    sqrt (M.chargeCost (L u) M.meshLaw) ≤ M.factorCost u.1.1*M.chargeBill V P u h := by
  refine (sqrt_le_sqrt (l.square u h)).trans_eq ?_
  rw [mul_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (M.bill_magnetic_nn ..),mul_comm]
  rfl

theorem raw_price :
    M.edgeBill (L u) M.meshLaw ≤ M.debit V (M.rawTicket P) u h := by
  rw [debit,rawTicket,bill_join,bill_scale,edgeBill,Real.sqrt_mul measureReal_nonneg,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (M.marked_factor l u h)
    (sqrt_nonneg _))

theorem dressed_price :
    M.dressedPrice (B.bare.entry u) M.meshLaw (L u) ≤ M.debit V (M.dressedTicket B P) u h := by
  rw [dressedTicket,debit_join,debit,bill_scale]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (M.bare_inverse B u h)) (M.raw_price l u h)

theorem terminal_price :
    M.terminalPrice (B.bare.entry u) M.meshLaw (L u) ≤
      M.terminalRate B u.1.1*M.chargeBill V P u h := by
  unfold terminalPrice
  rw [Real.sqrt_mul measureReal_nonneg]
  have q:=M.marked_factor l u h
  have w:=M.bare_inverse B u h
  have s:=M.base_cost B u h
  have a:=M.bill_magnetic_nn V P u h
  have b:=M.factor_paid.2.1 u.1.1
  have d:=(M.inverse_paid B).2.1 u.1.1
  have g:=M.chargeCost_nn (B.bare.entry u) M.meshLaw
  have k:=zero_le_one.trans (M.blockRate_one (B.bare.entry u) M.meshLaw)
  refine (add_le_add q (mul_le_mul (sqrt_le_sqrt s)
    (mul_le_mul w (mul_le_mul_of_nonneg_left q (sqrt_nonneg _)) (by positivity) d)
    (by positivity) (sqrt_nonneg _))).trans_eq ?_
  unfold terminalRate incomingRate
  ring

end Model

end UV.OpticalMoment
