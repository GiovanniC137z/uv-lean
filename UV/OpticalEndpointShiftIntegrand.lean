import UV.OpticalEndpointShiftBoundary
import UV.OpticalEndpointHopJoint

/-! The full joint space is a disjoint union over the unmarked count. Each component uses the same radial variable for the two sides of every cut. -/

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


variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n d:ℕ} {l r:List (Fin n)} {ν:Measure Y}
    {F:M.Base X n × Y→ℂ} {P:M.Base X n × Y→Ports d}
    {f:∀ m:ℕ,M.Input X Y n × Extra d m→Moves}

abbrev Every (X Y:Type) (n d:ℕ) := Σ b:ℕ,M.Input X Y n × Extra d b
def everyLaw (n d:ℕ) (μ:Measure X) (ν:Measure Y) :=
  Series.aggregate (M.ensemble n μ ν) (M.extraLaw d)
def atPorts (q:M.Input X Y n) : M.Base X n × Y :=
  ((q.1,q.2.1,q.2.2.1),q.2.2.2)

theorem atPorts_m : Measurable (M.atPorts (X:=X) (Y:=Y) (n:=n)) :=
  (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd

def collected (F:M.Base X n × Y→ℂ) (P:M.Base X n × Y→Ports d)
    (f:∀ m:ℕ,M.Input X Y n × Extra d m→Moves) (D:BundleGap) (k:D.Sector)
    (v w:RadialL2) (q:M.Every X Y n d) :=
  M.jointReference D v w q.2.1.1*F (M.atPorts q.2.1)*
    M.closedCycles D k q.2.1.1 (P (M.atPorts q.2.1)) (fun a=>f q.1 (q.2.1,a)) q.2.2.1 q.2.2.2

theorem collected_m (g:M.Staged l r ν F P) (m:∀ a,Measurable (f a)) (D:BundleGap)
    (k:D.Sector) (v w:RadialL2) : Measurable (M.collected F P f D k v w) := by
  apply Series.stage_m
  intro a
  let Ω:=M.Input X Y n × Extra d a
  let u:=fun x:Ω=>M.atPorts x.1
  have b:Measurable u:=M.atPorts_m.comp measurable_fst
  have e:Measurable (fun z:Ω × Extra d a=>f a (z.1.1,z.2)) :=
    (m a).comp (f:=fun z:Ω × Extra d a=>(z.1.1,z.2)) (measurable_fst.fst.prodMk measurable_snd)
  exact (((M.jointReference_m D v w).comp measurable_fst.fst).mul (g.1.comp b)).mul
    (M.cycles_m D k (p:=fun x:Ω=>x.1.1) (f:=fun x:Ω=>fun y=>f a (x.1,y))
      measurable_fst.fst (g.2.1.comp b) e measurable_snd.fst measurable_snd.snd)

end Model

end UV.OpticalMoment
