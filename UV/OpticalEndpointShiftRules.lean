import UV.OpticalEndpointShiftAssembly

/-! Construction rules for sets of charged returns. Only the graph and word rules for their constituents are inputs. No absolute-integrability premise occurs in the syntax. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


variable {X Y Z:Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {n a b d:ℕ} {l r j k:List (Fin n)} {ν:Measure Y} {ρ:Measure Z} [SFinite ν] [SFinite ρ]

inductive Returns (X:Type) [MeasurableSpace X] (n:ℕ) :
    List (Fin n)→List (Fin n)→{Y:Type}→ [MeasurableSpace Y]→(ν:Measure Y)→
      [SFinite ν]→(M.Base X n × Y→ℂ)→{d:ℕ}→(M.Base X n × Y→Ports d)→Prop where
  | openChain {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {l r F}
      (h:M.Bare X n l r ν F) : Returns X n l r ν F (fun _=>Ports.empty)
  | closed {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {l r D}
      (h:M.Route X n true l r ν D) (F G:M.Shore X Y n) :
      Returns X n (l++(F.main.ends.ids++G.extra.ids)) (r++(G.main.ends.ids++F.extra.ids))
        (ν.prod Measure.count) D (M.unsewn F G)
  | factor {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν] {l r F d} {P:M.Base X n × Y→Ports d}
      (h:Returns X n l r ν F P) (H:M.Mask (fun q:M.Base X n × Y=>q.1.1)) :
      Returns X n l r ν (fun q=>H.value q*F q) P
  | product {Y Z:Type} [MeasurableSpace Y] [MeasurableSpace Z] {ν:Measure Y} {ρ:Measure Z}
      [SFinite ν] [SFinite ρ] {l r u v F G a b} {P:M.Base X n × Y→Ports a} {Q:M.Base X n × Z→Ports b}
      (f:Returns X n l r ν F P) (g:Returns X n u v ρ G Q) :
      Returns X n (l++u) (r++v) (ν.prod ρ) (fun q=>F (q.1,q.2.1)*G (q.1,q.2.2))
        (fun q=>(P (q.1,q.2.1)).add (Q (q.1,q.2.2)))

theorem returns_rule {D:M.Base X n × Y→ℂ} {P:M.Base X n × Y→Ports d}
    (h:M.Returns X n l r ν D P) : M.Staged l r ν D P := by
  induction h with
  | openChain e=>exact M.staged_base e
  | closed e F G=>exact M.marked_port e F G
  | factor _ H ih=>exact M.staged_factor ih H
  | product _ _ ih ik=>exact M.staged_pair ih ik

end Model

end UV.OpticalMoment
