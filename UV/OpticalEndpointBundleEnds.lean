import UV.OpticalEndpointBundleEdge

/-! Boundary slots, including a word with no interior mark. All estimates are for the fixed-time kernel itself against spatial sections. -/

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

variable {I J:Type} [Countable I] [Countable J] [DecidableEq I] (b:M.CarrierBasis I)
  (d:HilbertBasis J ℂ M.Space)
  {V:ℝ} {P Q R:M.Ticket n} {v w:M.Trial n→M.Space}
  {L:M.Trial n→Entry Mesh} (B:M.LiftData n)

theorem bundle_in (x:M.EndVector V P v) (i j:Bool) (s:ℝ) :
    M.EndVector V ((Ticket.scale _ (M.incoming_paid B)).join P)
      (fun u=>M.incomingLine (B.bare.entry u) M.meshLaw b i j s (v u)) := by
  refine ⟨M.family_in M.meshLaw b x.m B.bare.meas i j s,fun u h=>?_⟩
  rw [bill_join,bill_scale,incomingRate,mul_assoc]
  exact (M.incoming_bound (B.bare.entry u) M.meshLaw b i j s (v u)).trans
    (mul_le_mul (M.bare_inverse B u h) (mul_le_mul_of_nonneg_left (x.bd u h)
      (sqrt_nonneg _)) (by positivity) ((M.inverse_paid B).2.1 _))

include d
theorem bundle_out (x:M.EndVector V P v) (a:M.Priced V Q L) (i j:Bool) (s:ℝ) :
    M.EndVector V (((Ticket.scale _ (M.terminal_paid B)).join Q).join P)
      (fun u=>(M.terminalRow (B.bare.entry u) M.meshLaw b i j s (L u)).adjoint (v u)) := by
  refine ⟨M.family_out M.meshLaw b d x.m B.bare.meas a.m i j s,fun u h=>?_⟩
  rw [bill_join,bill_join,bill_scale]
  exact (M.outgoing_bound (B.bare.entry u) M.meshLaw b i j s (L u) (v u)).trans
    (mul_le_mul (M.terminal_price B a u h) (x.bd u h) (norm_nonneg _)
      (mul_nonneg ((M.terminal_paid B).2.1 _) (M.bill_magnetic_nn ..)))

theorem bundle_pair (x:M.EndVector V P v) (y:M.EndVector V Q w) (i j:Bool) (s t:ℝ) :
    M.Piece V (P.join ((Ticket.scale _ (M.pair_paid B)).join Q)) (Measure.dirac ())
      (fun u _=>⟪v u,M.boundaryPair (B.bare.entry u) M.meshLaw b i j t s (w u)⟫) := by
  refine ⟨(M.family_pair M.meshLaw b d x.m y.m B.bare.meas i j t s).comp measurable_fst,fun u h=>?_⟩
  rw [lintegral_dirac,←ofReal_norm_eq_enorm,debit,bill_join,bill_join,bill_scale]
  apply ENNReal.ofReal_le_ofReal
  refine (norm_inner_le_norm ..).trans (mul_le_mul (x.bd u h) ?_ (norm_nonneg _)
    (M.bill_magnetic_nn ..))
  have a:=M.base_cost B u h
  have c:=M.bare_inverse B u h
  have r:=zero_le_one.trans (M.blockRate_one (B.bare.entry u) M.meshLaw)
  have e:=(M.inverse_paid B).2.1 u.1.1
  refine (M.pair_cap _ M.meshLaw b i j t s (w u)).trans ?_
  refine (add_le_add (y.bd u h) (mul_le_mul (sqrt_le_sqrt a)
    (mul_le_mul c (mul_le_mul_of_nonneg_left (y.bd u h) (sqrt_nonneg _))
      (by positivity) e) (by positivity) (sqrt_nonneg _))).trans_eq ?_
  unfold pairRate incomingRate
  ring

end Model

end UV.OpticalMoment
