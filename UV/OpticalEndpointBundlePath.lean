import UV.OpticalEndpointBundleEdge
import UV.OpticalEndpointBundleCycle

/-! Each concatenation inserts one independent carrier mode. Joint measurability and the full absolute estimate are retained as the word grows. -/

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

structure SeriesWord (w:Waves X M.Track) (μ:Measure X) [SFinite μ] (b:M.CarrierBasis I)
    (V:ℝ) (P:M.Ticket n) (ν:Measure Y) [SFinite ν]
    (G:M.Trial n→M.Act) (F:M.Trial n→M.Track→M.Track→Y→ℂ) : Prop where
  chain:∀ u h,Chain w μ b ν (G u) (F u) (M.debit V P u h)
  m:∀ {Z:Type} [MeasurableSpace Z] {p:Z→M.Trial n} {x y:Z→M.Track} {r:Z→Y},
    Measurable p→StronglyMeasurable x→StronglyMeasurable y→Measurable r→
    Measurable (fun a=>F (p a) (x a) (y a) (r a))

omit [Countable I] in
theorem identity_gap (w:Waves X M.Track) (μ:Measure X) [SFinite μ] (b:M.CarrierBasis I)
    (V:ℝ) (n:ℕ) :
    M.SeriesWord w μ b V (.unit:M.Ticket n) μ (fun _=>1)
      (fun _ x y k=>⟪x,w.ψ k⟫*⟪w.ψ k,y⟫) := by
  refine ⟨fun u h=>?_,?_⟩
  · rw [debit_unit];exact .gap
  intro Z _ p x y r m a c f
  exact ((a.inner (w.m.comp_measurable f)).mul ((w.m.comp_measurable f).inner c)).measurable

theorem precompose_slot (q:M.SlotEdge b V Q U) (e:M.SeriesWord w μ b V P ν G F) :
    M.SeriesWord w μ b V (Q.join P) (μ.prod ν) (fun u=>U u*G u)
      (fun u x y z=>⟪x,w.ψ z.1⟫*F u ((U u).adjoint (w.ψ z.1)) y z.2) := by
  refine ⟨fun u h=>?_,?_⟩
  · rw [debit_join]
    exact .next _ (q.hs u h) ENNReal.ofReal_ne_top (e.chain u h)
  intro Z _ p x y r m a c f
  exact (a.inner (w.m.comp_measurable f.fst)).measurable.mul
    (e.m m (((q.m.adj b).compose m).act b (w.m.comp_measurable f.fst)) c f.snd)

end Model

end UV.OpticalMoment
