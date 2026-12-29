import UV.RelativisticFlightTowerSeries

/-! Absolute sewing of open chains and the exact matrix element they yield. -/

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
    {x y:Shot n→D.Film M}

def strand (x y:Shot n→D.Film M) (F:Shot n→D.Film M→D.Film M→Y→ℂ)
    (u:Modes Photon n) (p:Site × Y):=F (u,p.1) (x (u,p.1)) (y (u,p.1)) p.2

include t e
theorem scene_line (a:SceneTip M D Q x) (b:SceneTip M D R y):
    Piece M (P.join (Q.join R)) (Measure.count.prod ν) (strand M D x y F):=by
  refine ⟨?_,fun u α h z=>?_⟩
  · let z:=fun p:Modes Photon n × Site × Y=>(p.1,p.2.1)
    have v:Measurable z:=measurable_fst.prodMk measurable_snd.fst
    exact e.m v (a.m.comp_measurable v) (b.m.comp_measurable v) measurable_snd.snd
  rw [invoice_join,invoice_join]
  refine (lintegral_prod_le _).trans (le_trans ?_
    (mul_le_mul' le_rfl ((a.mass u α h (Fee.both (Fee.both z).2).1).pair (b.mass u α h (Fee.both (Fee.both z).2).2))))
  rw [←lintegral_const_mul' _ _ (finite M _ _ _)]
  exact lintegral_mono fun k=>((e.chain u α h (Fee.both z).1 k).absolute t (x (u,k)) (y (u,k))).trans_eq
    (mul_assoc _ _ _)
theorem scene_matrix (x y:Shot n→D.Film M) (u:Modes Photon n) (k:Site):
    (∫ p,strand M D x y F u (k,p) ∂ν)=⟪x (u,k),G (u,k) (y (u,k))⟫:=
  (e.chain u _ P.pos le_rfl k).sewn t (x (u,k)) (y (u,k))

end Visits
end Tower
end Model
end UV.OpticalMoment
