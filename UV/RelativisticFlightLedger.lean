import UV.RelativisticFlightMarks

/-! Bookkeeping of paired frequency labels. A flight and a hop can each contain both ends of the same photon. -/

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

variable (p:M.Path) (hp:M.inside p) (w:Gap.envelope p≠⊤) (z:Modes Photon n)
def flightSubtotal (l:List (Fin n)) := (l.map fun i=>M.flightRoof p hp w (z i)).prod
theorem flightSubtotal_nn (l:List (Fin n)):0≤M.flightSubtotal p hp w z l:=by
  induction l with
  | nil=>simp [flightSubtotal]
  | cons i l ih=>exact mul_nonneg (M.flightRoof_nn p hp w (z i)) ih

def amount (P:M.Ticket n):=P.rate p*M.flightSubtotal p hp w z P.left*
    M.flightSubtotal p hp w z P.right
theorem amount_nn (P:M.Ticket n):0≤M.amount p hp w z P:=
  mul_nonneg (mul_nonneg (P.paid.2.1 p) (M.flightSubtotal_nn ..)) (M.flightSubtotal_nn ..)
theorem amount_unit:M.amount p hp w z .unit=1:=by
  simp [amount,Ticket.unit,Ticket.fixed,flightSubtotal]
theorem amount_scale {R:M.Path→ℝ} (a:M.Affordable R):M.amount p hp w z (.scale R a)=R p:=by
  simp [amount,Ticket.scale,flightSubtotal]
theorem amount_fixed (c:ℝ) (h:0≤c):M.amount p hp w z (.fixed c h)=c:=by
  simp [amount,Ticket.fixed,flightSubtotal]
theorem amount_join (P Q:M.Ticket n):M.amount p hp w z (P.join Q)=
    M.amount p hp w z P*M.amount p hp w z Q:=by
  simp only [amount,Ticket.join,flightSubtotal,List.map_append,List.prod_append]
  ring

def FlightEnd.tally {M:Model} (d:M.FlightEnd n) (R:M.Path→ℝ) (a:M.Affordable R):M.Ticket n:=
  ⟨if d.right then [] else [d.i],if d.right then [d.i] else [],R,a⟩

theorem amount_end (d:M.FlightEnd n) {R:M.Path→ℝ} (a:M.Affordable R):
    M.amount p hp w z (d.tally R a)=R p*M.flightRoof p hp w (z d.i):=by
  cases h:d.right <;> simp [amount,FlightEnd.tally,flightSubtotal,h]

def flightTicket : ℕ→List (M.FlightEnd n)→M.Ticket n
  | _,[]=>.unit
  | q,d::l=>(d.tally _ (M.premium_paid q)).join (flightTicket (2*q) l)

def hopTicket : List (M.FlightEnd n)→M.Ticket n
  | []=>.unit
  | d::l=>(d.tally _ (M.fixed_afford zero_le_one)).join (hopTicket l)

variable (P Q:M.Ticket n) (u:M.Trial n) (h:M.ready u)
def invoice:=ENNReal.ofReal (M.amount u.1.1 h.1 h.2 u.2.2 P)
theorem invoice_join:M.invoice (P.join Q) u h=M.invoice P u h*M.invoice Q u h:=by
  rw [invoice,M.amount_join,ENNReal.ofReal_mul (M.amount_nn ..)];rfl
theorem invoice_finite:M.invoice P u h≠⊤:=ENNReal.ofReal_ne_top
theorem invoice_unit:M.invoice .unit u h=1:=by rw [invoice,M.amount_unit,ENNReal.ofReal_one]

end Model

end UV.OpticalMoment
