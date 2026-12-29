import UV.RelativisticFlightSeaSeries

/-! Spatial summation of tested open words after sewing every real time-frequency gap. The identity gap covers a first heat slot acting directly on a terminal flight. -/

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
    {x y:M.Shot n→M.film d}

def strand (x y:M.Shot n→M.film d) (F:M.Shot n→M.film d→M.film d→Y→ℂ)
    (u:M.Trial n) (p:Site × Y):=F (u,p.1) (x (u,p.1)) (y (u,p.1)) p.2

include t e
theorem scene_line (a:M.SceneTip d Q x) (b:M.SceneTip d R y):
    M.FlightPiece (P.join (Q.join R)) (Measure.count.prod ν) (M.strand x y F):=by
  refine ⟨?_,fun u h=>?_⟩
  · let z:=fun p:M.Trial n × Site × Y=>(p.1,p.2.1)
    have v:Measurable z:=measurable_fst.prodMk measurable_snd.fst
    exact e.m v (a.m.comp_measurable v) (b.m.comp_measurable v) measurable_snd.snd
  rw [M.invoice_join,M.invoice_join]
  refine (lintegral_prod_le _).trans (le_trans ?_
    (mul_le_mul' le_rfl ((a.mass u h).pair (b.mass u h))))
  rw [←lintegral_const_mul' _ _ (M.invoice_finite _ _ _)]
  exact lintegral_mono fun k=>((e.chain u h k).absolute t (x (u,k)) (y (u,k))).trans_eq
    (mul_assoc _ _ _)
theorem scene_matrix (x y:M.Shot n→M.film d) (u:M.Trial n) (h:M.ready u) (k:Site):
    (∫ p,M.strand x y F u (k,p) ∂ν)=⟪x (u,k),G (u,k) (y (u,k))⟫:=
  (e.chain u h k).sewn t (x (u,k)) (y (u,k))

end Model

end UV.OpticalMoment
