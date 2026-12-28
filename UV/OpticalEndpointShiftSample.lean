import UV.OpticalEndpointShiftReturnWord
import UV.OpticalEndpointShiftRules
import UV.OpticalEndpointShiftJoint

/-! A finite marked graph skeleton. Every remaining string and vacuum length is summed by the measure. A prescribed output displacement selects a matrix element on the allowed orbit. -/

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


open Hopping Product.Ports
open UV.FixedShell (Term)
structure OrbitSample where
  n:ℕ
  d:ℕ
  marks:ℕ
  aux:Type
  [ma:MeasurableSpace aux]
  μ:Measure aux
  [fa:IsFiniteMeasure μ]
  carrier:Type
  [mc:MeasurableSpace carrier]
  ν:Measure carrier
  [fc:SFinite ν]
  F:M.Base ((Fin marks→Tape) × aux) n × carrier→ℂ
  P:M.Base ((Fin marks→Tape) × aux) n × carrier→Ports d
  l:List (Fin n)
  r:List (Fin n)
  incidence:M.Returns ((Fin marks→Tape) × aux) n l r ν F P
  pairL:exactList l
  pairR:exactList r
  hops:M.Input ((Fin marks→Tape) × aux) carrier n × Plane d→Moves
  record_m:Measurable hops
  displacement:ℤ

attribute [instance] OrbitSample.ma OrbitSample.mc OrbitSample.fa OrbitSample.fc

variable (q:M.OrbitSample)
abbrev Context := (Fin q.marks→Tape) × q.aux
abbrev fixedLaw := (tuples M.strings q.marks).prod q.μ
abbrev sectorLaw := M.everyLaw q.n q.d (M.fixedLaw q) q.ν
def chronology (a:ℕ) (x:M.Input (M.Context q) q.carrier q.n × Extra q.d a) :=
  activeMoves (q.hops (x.1,fun i=>x.2.2 (Fin.castAdd a i))) x.2.1 x.2.2
theorem chronology_m (a:ℕ) : Measurable (M.chronology q a) :=
  active_m (d:=q.d) (n:=a) (q.record_m.comp (measurable_fst.prodMk
    (measurable_pi_lambda _ fun i=>(measurable_pi_apply (Fin.castAdd a i)).comp measurable_snd.snd)))
    measurable_snd.fst measurable_snd.snd

variable (D:BundleGap)
def gappedGraph:=M.collected q.F q.P (M.chronology q) D

theorem orbit_sf (small:2*|M.g|<M.m) : SFinite (M.sectorLaw q) := by
  letI:=M.strings_finite small
  exact M.every_sf _ small

theorem orbit_fibres (hb:M.E.b=0) (small:2*|M.g|<M.m) :
    D.BoundedFibres (M.gappedGraph q D) (M.sectorLaw q) := by
  letI:=M.strings_finite small
  exact M.changing_sectors _ hb small (M.returns_rule q.incidence) q.pairL q.pairR (M.chronology_m q) D

theorem orbit_sum (hb:M.E.b=0) (small:2*|M.g|<M.m) :
    ∃ C:ℝ,0≤C ∧ ∀ v w:D.Vector,
      Integrable (D.diagonal (D.translate q.displacement) (M.gappedGraph q D) v w)
        (Measure.count.prod (M.sectorLaw q)) ∧
      (∫ z,‖D.diagonal (D.translate q.displacement) (M.gappedGraph q D) v w z‖
        ∂Measure.count.prod (M.sectorLaw q))≤‖v‖*(C*‖w‖) := by
  letI:=M.orbit_sf q small
  exact D.direct_bound _ (M.orbit_fibres q D hb small)

def orbitTerm (small:2*|M.g|<M.m) (d:D.Trace) : Term :=
  letI:=M.orbit_sf q small
  { base:=ℕ × D.Sector × M.Every (M.Context q) q.carrier q.n q.d
    μ:=Measure.count.prod (Measure.count.prod (M.sectorLaw q))
    sf:=Measure.prod.instSFinite
    val:=D.prepared (D.translate q.displacement) (M.gappedGraph q D) d }

theorem orbit_trace (hb:M.E.b=0) (small:2*|M.g|<M.m) (d:D.Trace) :
    (M.orbitTerm q D small d).good := by
  letI:=M.orbit_sf q small
  exact D.trace_bound _ (M.orbit_fibres q D hb small) d

end Model

end UV.OpticalMoment
