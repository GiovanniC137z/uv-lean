import UV.OpticalEndpointBundleInputs
import UV.OpticalEndpointBundlePath

/-! At a single contact the trace splits into a product with a bare factor. Longer words use the dressed operator at each insertion. -/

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

inductive ModeEdge (b:M.CarrierBasis I) (B:M.LiftData n) (V:ℝ) :
    M.Ticket n→(M.Trial n→M.Act)→Prop
| raw {P L} (q:M.HopRule B V P L) (k:Bool) :
    ModeEdge b B V (M.rawTicket P) (fun u=>M.fullOp (L u) M.meshLaw k)
| dressed {P L} (q:M.HopRule B V P L) (i j k:Bool) :
    ModeEdge b B V (M.dressedTicket B P)
      (fun u=>M.dressedSlot (B.bare.entry u) M.meshLaw b i j k (L u))

theorem edge_estimate {U:M.Trial n→M.Act} (e:M.ModeEdge b B V P U) :
    M.SlotEdge b V P U := by
  cases e with
  | raw q k=>exact M.raw_edge b (M.hop_estimate q) k
  | dressed q i j k=>exact M.dressed_edge b B (M.hop_estimate q) i j k

inductive ModeWord (w:Waves X M.Track) (μ:Measure X) [SFinite μ]
    (b:M.CarrierBasis I) (B:M.LiftData n) (V:ℝ) :
    M.Ticket n→{Y:Type}→ [MeasurableSpace Y]→(ν:Measure Y)→ [SFinite ν]→
      (M.Trial n→M.Act)→(M.Trial n→M.Track→M.Track→Y→ℂ)→Prop
| gap : ModeWord w μ b B V .unit μ (fun _=>1) (fun _ x y k=>⟪x,w.ψ k⟫*⟪w.ψ k,y⟫)
| next {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {P F G Q U}
    (q:M.ModeEdge b B V Q U) (r:ModeWord w μ b B V P ν G F) :
    ModeWord w μ b B V (Q.join P) (μ.prod ν) (fun u=>U u*G u)
      (fun u x y z=>⟪x,w.ψ z.1⟫*F u ((U u).adjoint (w.ψ z.1)) y z.2)

theorem word_estimate {G:M.Trial n→M.Act} {F:M.Trial n→M.Track→M.Track→Y→ℂ}
    (e:M.ModeWord w μ b B V P ν G F) : M.SeriesWord w μ b V P ν G F := by
  induction e with
  | gap=>exact M.identity_gap w μ b V n
  | next q _ ih=>exact M.precompose_slot (M.edge_estimate q) ih

end Model

end UV.OpticalMoment
