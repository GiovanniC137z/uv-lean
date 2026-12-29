import UV.RelativisticFlightTowerPieces
import UV.RelativisticFlightSeaSeries

/-! All internal time-frequency resolutions use a single tight frame. The identity and multiplication rules are exact operator sewing identities. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}
variable (D:Hop)
open UV.FixedShell
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q R:Fee n}
variable {w:Waves X (D.Film M)}
    {U G L:Shot n→Op M D} {F:Shot n→D.Film M→D.Film M→Y→ℂ}

structure Splice (w:Waves X (D.Film M)) (μ:Measure X) [SFinite μ]
    (P:Fee n) (ν:Measure Y) [SFinite ν]
    (G:Shot n→Op M D) (F:Shot n→D.Film M→D.Film M→Y→ℂ):Prop where
  chain:∀ u a,0<a→a≤P.gain→∀ k,Chain w μ (D.film M) ν (G (u,k)) (F (u,k)) (invoice M P a u)
  m:∀ {Z:Type} [MeasurableSpace Z] {p:Z→Shot n} {x y:Z→D.Film M} {r:Z→Y},
    Measurable p→StronglyMeasurable x→StronglyMeasurable y→Measurable r→
    Measurable (fun a=>F (p a) (x a) (y a) (r a))

theorem splice_unit (w:Waves X (D.Film M)) (μ:Measure X) [SFinite μ] (n:ℕ):
    Splice M D w μ (.empty:Fee n) μ (fun _=>1)
      (fun _ x y k=>⟪x,w.ψ k⟫*⟪w.ψ k,y⟫):=by
  refine ⟨fun u a _ _ _=>?_,?_⟩
  · rw [invoice_unit];exact .gap
  intro Z _ p x y r _ a c f
  exact ((a.inner (w.m.comp_measurable f)).mul ((w.m.comp_measurable f).inner c)).measurable

theorem splice_next (q:SceneEdge M D Q U) (e:Splice M D w μ P ν G F):
    Splice M D w μ (Q.join P) (μ.prod ν) (fun u=>U u*G u)
      (fun u x y z=>⟪x,w.ψ z.1⟫*F u ((U u).adjoint (w.ψ z.1)) y z.2):=by
  refine ⟨fun u a h z k=>?_,?_⟩
  · rw [invoice_join]
    obtain ⟨f,b,c⟩:=q.hs u a h (Fee.both z).1
    exact .next _ ((c k).mono _ (b.point k)) (finite M _ _ _) (e.chain u a h (Fee.both z).2 k)
  intro Z _ p x y r m a c f
  exact (a.inner (w.m.comp_measurable f.fst)).measurable.mul
    (e.m m (((q.m.adj (D.film M)).compose m).act (D.film M)
      (w.m.comp_measurable f.fst)) c f.snd)

end Visits
end Tower
end Model
end UV.OpticalMoment
