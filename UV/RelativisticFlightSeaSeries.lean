import UV.RelativisticFlightSeaPrice

/-! A chain with one independently integrated spin and real time frequency at each break. The momentum in each gap is the retained lattice index plus its photon routing. -/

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
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
open UV.FixedShell
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q R:M.Ticket n}
variable {w:Waves X (M.film d)}
    {U G L:M.Shot n→M.scene d} {F:M.Shot n→M.film d→M.film d→Y→ℂ}

structure Splice (d:ℕ) (w:Waves X (M.film d)) (μ:Measure X) [SFinite μ]
    (P:M.Ticket n) (ν:Measure Y) [SFinite ν]
    (G:M.Shot n→M.scene d) (F:M.Shot n→M.film d→M.film d→Y→ℂ):Prop where
  chain:∀ u h k,Chain w μ (M.filmBasis d) ν (G (u,k)) (F (u,k)) (M.invoice P u h)
  m:∀ {Z:Type} [MeasurableSpace Z] {p:Z→M.Shot n} {x y:Z→M.film d} {r:Z→Y},
    Measurable p→StronglyMeasurable x→StronglyMeasurable y→Measurable r→
    Measurable (fun a=>F (p a) (x a) (y a) (r a))

theorem splice_unit (w:Waves X (M.film d)) (μ:Measure X) [SFinite μ] (n:ℕ):
    M.Splice d w μ (.unit:M.Ticket n) μ (fun _=>1)
      (fun _ x y k=>⟪x,w.ψ k⟫*⟪w.ψ k,y⟫):=by
  refine ⟨fun u h _=>?_,?_⟩
  · rw [M.invoice_unit];exact .gap
  intro Z _ p x y r _ a c f
  exact ((a.inner (w.m.comp_measurable f)).mul ((w.m.comp_measurable f).inner c)).measurable

theorem splice_next (q:M.SceneEdge d Q U) (e:M.Splice d w μ P ν G F):
    M.Splice d w μ (Q.join P) (μ.prod ν) (fun u=>U u*G u)
      (fun u x y z=>⟪x,w.ψ z.1⟫*F u ((U u).adjoint (w.ψ z.1)) y z.2):=by
  refine ⟨fun u h k=>?_,?_⟩
  · rw [M.invoice_join]
    obtain ⟨f,b,c⟩:=q.hs u h
    exact .next _ ((c k).mono _ (b.point k)) (M.invoice_finite _ _ _) (e.chain u h k)
  intro Z _ p x y r m a c f
  exact (a.inner (w.m.comp_measurable f.fst)).measurable.mul
    (e.m m (((q.m.adj (M.filmBasis d)).compose m).act (M.filmBasis d)
      (w.m.comp_measurable f.fst)) c f.snd)

end Model

end UV.OpticalMoment
