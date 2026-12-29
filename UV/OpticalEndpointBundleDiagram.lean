import UV.OpticalEndpointBundleRules
import UV.OpticalEndpointBundleGroup

/-! The graph grammar has no proof fields for absolute summability. Closing, opening and multiplying finite words derive that estimate from their vertices. -/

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

open UV.SlabPhoton.Vacuum Rotor


variable {n:ℕ} {V:ℝ} {P Q R:M.Ticket n}
variable {I:Type} [Countable I] [DecidableEq I] {b:M.CarrierBasis I} {B:M.LiftData n}
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν] {w:Waves X M.Track}

inductive BundleGraph (w:Waves X M.Track) (μ:Measure X) [SFinite μ]
    (b:M.CarrierBasis I) (B:M.LiftData n) (V:ℝ) :
    M.Ticket n→{Y:Type}→ [MeasurableSpace Y]→(ν:Measure Y)→ [SFinite ν]→
      (M.Trial n→Y→ℂ)→Prop
| empty : BundleGraph w μ b B V .unit (Measure.dirac ()) (fun _ _=>1)
| cycle {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P Q R F G U D}
    (e:M.ModeWord w μ b B V P ν G F) (q:M.ModeEdge b B V Q U) (k:M.ModeEdge b B V R D) :
    BundleGraph w μ b B V (P.join (Q.join R)) (μ.prod ν)
      (fun u=>Magnetic.close w (U u) (D u) (F u))
| line {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P Q R S F G L x y}
    (e:M.ModeWord w μ b B V P ν G F) (q:M.HopRule B V Q L)
    (a:M.ChargedInput V R x) (c:M.ChargedInput V S y) (i j k l:Bool) (s t:ℝ) :
    BundleGraph w μ b B V
      ((P.join (((Ticket.scale _ (M.terminal_paid B)).join Q).join R)).join
        ((Ticket.scale _ (M.incoming_paid B)).join S)) ν
      (fun u=>F u ((M.terminalRow (B.bare.entry u) M.meshLaw b i j t (L u)).adjoint (x u))
        (M.incomingLine (B.bare.entry u) M.meshLaw b k l s (y u)))
| direct {P Q x y} (a:M.ChargedInput V P x) (c:M.ChargedInput V Q y) (i j:Bool) (s t:ℝ) :
    BundleGraph w μ b B V (P.join ((Ticket.scale _ (M.pair_paid B)).join Q)) (Measure.dirac ())
      (fun u _=>⟪x u,M.boundaryPair (B.bare.entry u) M.meshLaw b i j t s (y u)⟫)
| product {Y Z:Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {ν:Measure Y} {ρ:Measure Z} [SFinite ν] [SFinite ρ] {P Q F G}
    (e:BundleGraph w μ b B V P ν F) (a:BundleGraph w μ b B V Q ρ G) :
    BundleGraph w μ b B V (P.join Q) (ν.prod ρ) (fun u z=>F u z.1*G u z.2)
| weight {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P F}
    (e:BundleGraph w μ b B V P ν F) (a:ℂ) :
    BundleGraph w μ b B V ((Ticket.fixed ‖a‖ (norm_nonneg a)).join P) ν
      (fun u z=>a*F u z)

theorem bundle_graph {J:Type} [Countable J] (d:HilbertBasis J ℂ M.Space) (t:w.tight μ)
    (v:0<V) {F:M.Trial n→Y→ℂ} (e:M.BundleGraph w μ b B V P ν F) :
    M.Piece V P ν F := by
  induction e with
  | empty=>exact M.unmarked_piece n V
  | cycle e q k=>exact M.close_piece t (M.word_estimate e) (M.edge_estimate q) (M.edge_estimate k)
  | line e q a c i j k l s r=>
    exact M.open_piece t (M.word_estimate e)
      (M.bundle_out b d B (M.input_estimate v a) (M.hop_estimate q) i j r)
      (M.bundle_in b B (M.input_estimate v c) k l s)
  | direct a c i j s r=>
    exact M.bundle_pair b d B (M.input_estimate v a) (M.input_estimate v c) i j s r
  | product _ _ f g=>exact M.combine_piece f g
  | weight _ a ih=>exact M.scalar_piece ih a

end Model

end UV.OpticalMoment
