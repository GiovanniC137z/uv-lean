import UV.RelativisticFlightTowerHeatVertex

/-! The absolute visit integral is estimated before integrating the chord parameters. The remaining shell is a translated function of the physical spatial momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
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
open UV.FixedShell

namespace Mark
variable {M} (A:Mark M n) (D:Hop)

def mean (z:Modes Photon n) (t:ℝ) (x:S) (v:A.Fractions) (i j:State):=
  ∫ r,A.raw D z t r x v i j ∂visits
def avg (z:Modes Photon n) (t:ℝ) (x:S) (i j:State):=
  ∫ v,A.mean D z t x v i j ∂A.draw

variable {Y:Type} [MeasurableSpace Y] {z:Y→Modes Photon n} {t r:Y→ℝ} {x:Y→S} {v:Y→A.Fractions}
    {i j:Y→State}
theorem delta_m (b:Measurable z) (s:Measurable v):
    Measurable (fun y=>A.delta (z y) (v y)):=by
  exact Finset.measurable_fun_sum _ fun l _=>
    ((measurable_pi_apply l).comp s).smul ((A.endAt l).shift_m b)

theorem raw_m (b:Measurable z) (h:Measurable t) (d:Measurable r)
    (k:Measurable x) (s:Measurable v) (u:Measurable i) (w:Measurable j):
    Measurable (fun y=>A.raw D (z y) (t y) (r y) (x y) (v y) (i y) (j y)):=by
  have e:Measurable (fun y=>A.lookup (z y)):=measurable_pi_lambda _ fun l=>
    ((measurable_pi_apply (A.endAt l).i).comp b).fst
  have f:Measurable (fun q:(ℝ × S) × (Fin A.degree→Site) × State × State=>
      D.piece q.1.1 (A.polar q.2.1) q.1.2 q.2.2.1 q.2.2.2):=
    measurable_from_prod_countable_left fun u=>D.piece_m (A.polar u.1) u.2.1 u.2.2
  have kk:Measurable (fun y=>x y+A.delta (z y) (v y)):=k.add (A.delta_m b s)
  let R:Y→(ℝ × S) × (Fin A.degree→Site) × State × State:=
    fun y=>((r y,x y+A.delta (z y) (v y)),A.lookup (z y),i y,j y)
  have rM:Measurable R:=(d.prodMk kk).prodMk (e.prodMk (u.prodMk w))
  have fe:=f.comp rM
  have ge:Measurable (fun y=>(r y:ℂ)^A.degree*hits M A.list (t y) (r y) (z y)):=
    ((Complex.continuous_ofReal.measurable.comp d).pow_const A.degree).mul (hits_m M A.list h d b)
  exact fe.mul ge

theorem mean_m (b:Measurable z) (h:Measurable t) (k:Measurable x)
    (s:Measurable v) (u:Measurable i) (w:Measurable j):
    Measurable (fun y=>A.mean D (z y) (t y) (x y) (v y) (i y) (j y)):=
  (A.raw_m D (b.comp measurable_fst) (h.comp measurable_fst) measurable_snd (k.comp measurable_fst)
    (s.comp measurable_fst) (u.comp measurable_fst)
    (w.comp measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable

theorem avg_m (b:Measurable z) (h:Measurable t) (k:Measurable x)
    (u:Measurable i) (w:Measurable j):
    Measurable (fun y=>A.avg D (z y) (t y) (x y) (i y) (j y)):=
  (A.mean_m D (b.comp measurable_fst) (h.comp measurable_fst) (k.comp measurable_fst)
    measurable_snd (u.comp measurable_fst)
    (w.comp measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable

end Mark

end Visits
end Tower
end Model
end UV.OpticalMoment
