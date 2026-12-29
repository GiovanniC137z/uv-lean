import UV.RelativisticFlightTowerSeries

/-! The closed words have two Hilbert–Schmidt factors. Their simultaneous absolutely convergent resolution computes the renormalization-free relative trace. -/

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

variable (t:w.tight μ) (e:Splice M D w μ P ν G F)
def circleValue (w:Waves X (D.Film M)) (U L:Shot n→Op M D)
    (F:Shot n→D.Film M→D.Film M→Y→ℂ) (u:Modes Photon n) (p:Site × X × Y):=
  Magnetic.close w (U (u,p.1)) (L (u,p.1)) (F (u,p.1)) p.2

include e
theorem scene_m (a:SceneEdge M D Q U) (b:SceneEdge M D R L):
    Measurable (Function.uncurry (circleValue M D w U L F)):=by
  let z:=fun p:Modes Photon n × Site × X × Y=>(p.1,p.2.1)
  have p:Measurable z:=measurable_fst.prodMk measurable_snd.fst
  have c:StronglyMeasurable (fun s:Modes Photon n × Site × X × Y=>w.ψ s.2.2.1):=
    w.m.comp_measurable measurable_snd.snd.fst
  have g:=((a.m.adj (D.film M)).compose (g:=z) p).act (D.film M) c
  have l:=(b.m.compose (g:=z) p).act (D.film M) c
  exact e.m (p:=z) (r:=fun x=>x.2.2.2) p g l measurable_snd.snd.snd

include t
theorem scene_cycle (a:SceneEdge M D Q U) (b:SceneEdge M D R L):
    Piece M (P.join (Q.join R)) (Measure.count.prod (μ.prod ν))
      (circleValue M D w U L F):=by
  refine ⟨scene_m M D e a b,fun u α h z=>?_⟩
  obtain ⟨f,r,j⟩:=a.hs u α h (Fee.both (Fee.both z).2).1
  obtain ⟨g,s,l⟩:=b.hs u α h (Fee.both (Fee.both z).2).2
  rw [invoice_join,invoice_join]
  refine (lintegral_prod_le _).trans (le_trans ?_ (mul_le_mul' le_rfl (r.pair s)))
  rw [←lintegral_const_mul' _ _ (finite M _ _ _)]
  have r₀ (k:Site):(∫⁻ p,‖Magnetic.close w (U (u,k)) (L (u,k)) (F (u,k)) p‖ₑ ∂μ.prod ν)≤
      invoice M P α u*(f k*g k):=(e.chain u α h (Fee.both z).1 k).close_bound t (j k) (l k)
  apply lintegral_mono
  intro k
  exact r₀ k

theorem scene_trace (a:SceneEdge M D Q U) (b:SceneEdge M D R L)
    (u:Modes Photon n) (k:Site):
    (∫ p,circleValue M D w U L F u (k,p) ∂μ.prod ν)=
      ∑' j,⟪(G (u,k)*L (u,k)).adjoint (D.film M j),U (u,k) (D.film M j)⟫:=by
  obtain ⟨f,r,j⟩:=a.hs u _ Q.pos le_rfl
  obtain ⟨g,s,l⟩:=b.hs u _ R.pos le_rfl
  exact ((e.chain u _ P.pos le_rfl k).close_value t ((j k).mono _ (r.point k)) ((l k).mono _ (s.point k))
    (finite M _ _ _) (finite M _ _ _)).2

end Visits
end Tower
end Model
end UV.OpticalMoment
