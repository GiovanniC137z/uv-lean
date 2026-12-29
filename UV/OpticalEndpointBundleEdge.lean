import UV.OpticalEndpointBundlePrices

/-! Two operations for a marked slot. The raw form has one propagator and the dressed form has the full inverse block in front. The Schur split of the one-contact loop uses both forms. -/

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

abbrev Track := Lp ℂ 2 (M.spaceTime M.meshLaw)
abbrev Space := Lp ℂ 2 M.meshLaw
abbrev Act := M.Track→L[ℂ]M.Track

structure SlotEdge {I:Type} (b:M.CarrierBasis I) (V:ℝ) (P:M.Ticket n)
    (U:M.Trial n→M.Act) : Prop where
  m:Action U
  hs:∀ u h,HS b (U u) (M.debit V P u h)

structure EndVector {H:Type} [NormedAddCommGroup H] (V:ℝ) (P:M.Ticket n)
    (x:M.Trial n→H) : Prop where
  m:StronglyMeasurable x
  bd:∀ u h,‖x u‖≤M.chargeBill V P u h

structure Piece {Y:Type} [MeasurableSpace Y] (V:ℝ) (P:M.Ticket n)
    (ρ:Measure Y) (F:M.Trial n→Y→ℂ) : Prop where
  m:Measurable (Function.uncurry F)
  abs:∀ u h,(∫⁻ y,‖F u y‖ₑ ∂ρ)≤M.debit V P u h

variable {I:Type} [Countable I] [DecidableEq I] (b:M.CarrierBasis I)
variable {V:ℝ} {P:M.Ticket n} {L:M.Trial n→Entry Mesh} (B:M.LiftData n)
    (l:M.Priced V P L)

include l
omit [DecidableEq I] in
theorem raw_edge (k:Bool) :
    M.SlotEdge b V (M.rawTicket P) (fun u=>M.fullOp (L u) M.meshLaw k) :=
  ⟨M.family_op M.meshLaw b l.m k,fun u h=>(M.directed_hs (L u) M.meshLaw b k).mono b (M.raw_price l u h)⟩

theorem dressed_edge (i j k:Bool) :
    M.SlotEdge b V (M.dressedTicket B P)
      (fun u=>M.dressedSlot (B.bare.entry u) M.meshLaw b i j k (L u)) :=
  ⟨M.family_dressed M.meshLaw b B.bare.meas l.m i j k,fun u h=>
    (M.dressed_hs (B.bare.entry u) M.meshLaw b i j k (L u)).mono b
      (M.dressed_price B l u h)⟩

omit l in
theorem one_split (u:M.Trial n) (L:Entry Mesh) :
    let K:=B.bare.entry u
    M.invBlock K M.meshLaw b false true*M.fullOp L.dagger M.meshLaw true=
      -(M.dressedSlot K M.meshLaw b false false false K*M.fullOp L.dagger M.meshLaw true) ∧
    M.invBlock K M.meshLaw b true false*M.fullOp L M.meshLaw false=
      -(M.fullOp K.dagger M.meshLaw true*M.dressedSlot K M.meshLaw b false false false L) := by
  have q:=M.one_contact (B.bare.entry u) M.meshLaw b L
  exact ⟨q.1,q.2.1⟩

end Model

end UV.OpticalMoment
