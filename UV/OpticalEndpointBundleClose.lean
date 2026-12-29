import UV.OpticalEndpointBundlePath

/-! Open and cyclic words. The carrier integral recovers the operator matrix element or the basis trace on every supported path, including after the two-edge split of a single contact. -/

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

variable {I:Type} [Countable I] {b:M.CarrierBasis I}
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν] {w:Waves X M.Track}
  {V:ℝ} {P Q R:M.Ticket n} {U G D:M.Trial n→M.Act}
  {F:M.Trial n→M.Track→M.Track→Y→ℂ}

variable (t:w.tight μ) (e:M.SeriesWord w μ b V P ν G F)
include t e
theorem close_piece (q:M.SlotEdge b V Q U) (k:M.SlotEdge b V R D) :
    M.Piece V (P.join (Q.join R)) (μ.prod ν)
      (fun u=>Magnetic.close w (U u) (D u) (F u)) := by
  refine ⟨?_,fun u h=>?_⟩
  · have a:StronglyMeasurable (fun z:M.Trial n × X × Y=>w.ψ z.2.1):=
      w.m.comp_measurable measurable_snd.fst
    exact e.m measurable_fst (((q.m.adj b).compose measurable_fst).act b a)
      ((k.m.compose measurable_fst).act b a) measurable_snd.snd
  rw [debit_join,debit_join]
  exact (e.chain u h).close_bound t (q.hs u h) (k.hs u h)

theorem close_trace (q:M.SlotEdge b V Q U) (k:M.SlotEdge b V R D)
    (u:M.Trial n) (h:M.ready u) :
    (∫ z,Magnetic.close w (U u) (D u) (F u) z ∂μ.prod ν)=
      ∑' i,⟪(G u*D u).adjoint (b i),U u (b i)⟫ :=
  ((e.chain u h).close_value t (q.hs u h) (k.hs u h)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).2

variable {x y:M.Trial n→M.Track}
theorem open_piece (a:M.EndVector V Q x) (c:M.EndVector V R y) :
    M.Piece V ((P.join Q).join R) ν (fun u=>F u (x u) (y u)) := by
  refine ⟨e.m measurable_fst (a.m.comp_measurable measurable_fst)
    (c.m.comp_measurable measurable_fst) measurable_snd,fun u h=>?_⟩
  rw [debit_join,debit_join]
  refine ((e.chain u h).absolute t _ _).trans (mul_le_mul' (mul_le_mul' le_rfl ?_) ?_)
  · rw [←ofReal_norm_eq_enorm];exact ENNReal.ofReal_le_ofReal (a.bd u h)
  rw [←ofReal_norm_eq_enorm];exact ENNReal.ofReal_le_ofReal (c.bd u h)

theorem open_matrix (x y:M.Track) (u:M.Trial n) (h:M.ready u) :
    (∫ z,F u x y z ∂ν)=⟪x,G u y⟫ := (e.chain u h).sewn t x y

end Model

end UV.OpticalMoment
