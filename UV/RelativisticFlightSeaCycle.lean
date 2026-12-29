import UV.RelativisticFlightSeaSeries

/-! Absolute cycles keep a lattice index and every real carrier frequency. The intermediate factors use uniform bounds while two cut factors pay the full charged lattice sum by Cauchy–Schwarz. -/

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

variable (t:w.tight μ) (e:M.Splice d w μ P ν G F)
def circleValue (w:Waves X (M.film d)) (U L:M.Shot n→M.scene d)
    (F:M.Shot n→M.film d→M.film d→Y→ℂ) (u:M.Trial n) (p:Site × X × Y):=
  Magnetic.close w (U (u,p.1)) (L (u,p.1)) (F (u,p.1)) p.2

include e
theorem scene_m (a:M.SceneEdge d Q U) (b:M.SceneEdge d R L):
    Measurable (Function.uncurry (M.circleValue w U L F)):=by
  let z:=fun p:M.Trial n × Site × X × Y=>(p.1,p.2.1)
  have p:Measurable z:=measurable_fst.prodMk measurable_snd.fst
  have c:StronglyMeasurable (fun s:M.Trial n × Site × X × Y=>w.ψ s.2.2.1):=
    w.m.comp_measurable measurable_snd.snd.fst
  have g:=((a.m.adj (M.filmBasis d)).compose (g:=z) p).act (M.filmBasis d) c
  have l:=(b.m.compose (g:=z) p).act (M.filmBasis d) c
  exact e.m (p:=z) (r:=fun x=>x.2.2.2) p g l measurable_snd.snd.snd

include t
theorem scene_cycle (a:M.SceneEdge d Q U) (b:M.SceneEdge d R L):
    M.FlightPiece (P.join (Q.join R)) (Measure.count.prod (μ.prod ν))
      (M.circleValue w U L F):=by
  refine ⟨M.scene_m e a b,fun u h=>?_⟩
  obtain ⟨f,r,j⟩:=a.hs u h
  obtain ⟨g,s,l⟩:=b.hs u h
  rw [M.invoice_join,M.invoice_join]
  refine (lintegral_prod_le _).trans (le_trans ?_ (mul_le_mul' le_rfl (r.pair s)))
  rw [←lintegral_const_mul' _ _ (M.invoice_finite _ _ _)]
  have r₀ (k:Site):(∫⁻ p,‖Magnetic.close w (U (u,k)) (L (u,k)) (F (u,k)) p‖ₑ ∂μ.prod ν)≤
      M.invoice P u h*(f k*g k):=(e.chain u h k).close_bound t (j k) (l k)
  apply lintegral_mono
  intro k
  exact r₀ k

theorem scene_trace (a:M.SceneEdge d Q U) (b:M.SceneEdge d R L)
    (u:M.Trial n) (h:M.ready u) (k:Site):
    (∫ p,M.circleValue w U L F u (k,p) ∂μ.prod ν)=
      ∑' j,⟪(G (u,k)*L (u,k)).adjoint (M.filmBasis d j),U (u,k) (M.filmBasis d j)⟫:=by
  obtain ⟨f,r,j⟩:=a.hs u h
  obtain ⟨g,s,l⟩:=b.hs u h
  exact ((e.chain u h k).close_value t ((j k).mono _ (r.point k)) ((l k).mono _ (s.point k))
    (M.invoice_finite _ _ _) (M.invoice_finite _ _ _)).2

end Model

end UV.OpticalMoment
