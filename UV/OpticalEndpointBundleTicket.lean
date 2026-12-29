import UV.OpticalEndpointBundleStrings
import UV.OpticalEndpointBundleAttached
import UV.OpticalEndpointRotorCell

/-! A ticket records two incidences and the actual radial price. Multiplication concatenates incidences, so a self-contraction never loses one end of its photon. -/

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



open Gap Magnetic
structure Ticket (n:ℕ) where
  left:List (Fin n)
  right:List (Fin n)
  rate:M.Path→ℝ
  paid:M.Affordable rate

namespace Ticket
variable {M} {n:ℕ}
def fixed (c:ℝ) (a:0≤c) : M.Ticket n := ⟨[],[],fun _=>c,M.fixed_afford a⟩
def unit : M.Ticket n := fixed 1 zero_le_one
def scale (A:M.Path→ℝ) (a:M.Affordable A) : M.Ticket n := ⟨[],[],A,a⟩
def join (P Q:M.Ticket n) : M.Ticket n :=
  ⟨P.left++Q.left,P.right++Q.right,fun p=>P.rate p*Q.rate p,P.paid.mul Q.paid⟩
def settled (P:M.Ticket n) := exactList P.left ∧ exactList P.right
end Ticket

abbrev Trial (n:ℕ) := M.History × Rotor.Cell × Modes Photon n
variable {n:ℕ}
abbrev ready (u:M.Trial n) := M.inside u.1.1 ∧ Gap.envelope u.1.1≠⊤

theorem ready_m : MeasurableSet {u:M.Trial n|M.ready u} :=
  (M.inside_m.preimage measurable_fst.fst).inter
    ((measurableSet_singleton ⊤).compl.preimage (Gap.envelope_m.comp measurable_fst.fst))

variable (V:ℝ) (P Q:M.Ticket n) (u:M.Trial n) (h:M.ready u)
def chargeBill := P.rate u.1.1 * M.subtotal V u.1.1 h.1 h.2 u.2.2 P.left *
  M.subtotal V u.1.1 h.1 h.2 u.2.2 P.right
def debit := ENNReal.ofReal (M.chargeBill V P u h)
theorem bill_magnetic_nn : 0≤M.chargeBill V P u h :=
  mul_nonneg (mul_nonneg (P.paid.2.1 _) (M.subtotal_nn ..)) (M.subtotal_nn ..)
theorem bill_unit : M.chargeBill V .unit u h=1:=by
  simp [chargeBill,Ticket.unit,Ticket.fixed,subtotal]
theorem bill_scale (A:M.Path→ℝ) (a:M.Affordable A) :
    M.chargeBill V (.scale A a) u h=A u.1.1:=by simp [chargeBill,Ticket.scale,subtotal]
theorem bill_fixed (c:ℝ) (a:0≤c) :
    M.chargeBill V (.fixed c a) u h=c:=by simp [chargeBill,Ticket.fixed,subtotal]
theorem bill_join :
    M.chargeBill V (P.join Q) u h=M.chargeBill V P u h*M.chargeBill V Q u h := by
  simp only [chargeBill,Ticket.join,subtotal,List.map_append,List.prod_append]
  ring
theorem debit_unit : M.debit V .unit u h=1:=by rw [debit,M.bill_unit,ENNReal.ofReal_one]
theorem debit_join :
    M.debit V (P.join Q) u h=M.debit V P u h*M.debit V Q u h := by
  rw [debit,M.bill_join,ENNReal.ofReal_mul (M.bill_magnetic_nn ..)];rfl

end Model

end UV.OpticalMoment
