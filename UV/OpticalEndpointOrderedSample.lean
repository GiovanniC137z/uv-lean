import UV.OpticalEndpointOrderedJoint
import UV.OpticalEndpointHopExpanded

/-! All unmarked lengths and internal times with the original factors inside the absolute value. Each marked graph retains all the charged visits and independent photon variables. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping
open UV.FixedShell (Term Coeff)
open UV.FixedShell.Coeff
variable (R:M.SlabState) (small:2*|M.g|<M.m)

structure TimeSample where
  n : ℕ
  d : ℕ
  aux : Type
  [ma : MeasurableSpace aux]
  μ : Measure aux
  [fa : IsFiniteMeasure μ]
  carrier : Type
  [mc : MeasurableSpace carrier]
  ν : Measure carrier
  [fc : SFinite ν]
  F : M.Base ((Fin d→Tape) × aux) n × carrier→ℂ
  l : List (Fin n)
  r : List (Fin n)
  incidence : M.Graph ((Fin d→Tape) × aux) n l r ν F
  pairL : exactList l
  pairR : exactList r

attribute [instance] TimeSample.ma TimeSample.mc TimeSample.fa TimeSample.fc

variable (q:M.TimeSample)

def timeReading := M.integrand M.emptyFactor q.F

def timeTerm (small:2*|M.g|<M.m) (q:M.TimeSample) : Term :=
  letI:=M.timeSlots.strings_finite small
  letI:SFinite (carriers q.n q.ν):=Measure.prod.instSFinite
  letI:SFinite (tuples M.timeSlots.strings q.d):=inferInstance
  letI:SFinite ((tuples M.timeSlots.strings q.d).prod q.μ):=Measure.prod.instSFinite
  letI:SFinite (((tuples M.timeSlots.strings q.d).prod q.μ).prod (carriers q.n q.ν)):=Measure.prod.instSFinite
  { base:=M.Input ((Fin q.d→Tape) × q.aux) q.carrier q.n
    μ:=R.ρ.prod (((tuples M.timeSlots.strings q.d).prod q.μ).prod (carriers q.n q.ν))
    sf:=Measure.prod.instSFinite
    val:=M.timeReading q }

theorem time_finite : (M.timeTerm R small q).good := by
  letI:=M.timeSlots.strings_finite small
  exact M.ordered_joint R small q.incidence q.pairL q.pairR
    ((tuples M.timeSlots.strings q.d).prod q.μ)

def timeAbsolute :=
  ∫⁻ p,M.timeSlots.lengthSum q.d (fun z=>∫⁻ x,∫⁻ y,‖(M.timeSlots.timeBill z:ℂ)*
    M.timeReading q (p,(z,x),y)‖ₑ ∂carriers q.n q.ν ∂q.μ) ∂R.ρ

theorem time_graph :
    M.timeAbsolute R q=ENNReal.ofReal (M.timeTerm R small q).mass ∧ M.timeAbsolute R q<⊤ := by
  letI:=M.timeSlots.strings_finite small
  letI:SFinite (carriers q.n q.ν):=Measure.prod.instSFinite
  letI:SFinite (tuples M.timeSlots.strings q.d):=inferInstance
  letI:SFinite ((tuples M.timeSlots.strings q.d).prod q.μ):=Measure.prod.instSFinite
  letI:SFinite (((tuples M.timeSlots.strings q.d).prod q.μ).prod (carriers q.n q.ν)):=Measure.prod.instSFinite
  suffices h:M.timeAbsolute R q=ENNReal.ofReal (M.timeTerm R small q).mass from
    ⟨h,h.trans_lt ENNReal.ofReal_lt_top⟩
  have m:Measurable (M.timeReading q):=
    M.integrand_m (M.emptyFactor_m small) (M.graph_rule q.incidence).1
  rw [FixedShell.Term.mass,ofReal_integral_norm_eq_lintegral_enorm (M.time_finite R small q)]
  change _=(∫⁻ z,‖M.timeReading q z‖ₑ ∂R.ρ.prod
    (((tuples M.timeSlots.strings q.d).prod q.μ).prod (carriers q.n q.ν)))
  rw [lintegral_prod _ m.enorm.aemeasurable]
  apply lintegral_congr
  intro p
  exact (M.timeSlots.absolute_stretches small (μ:=q.μ) (ν:=carriers q.n q.ν)
    (F:=fun u=>M.timeReading q (p,u)) (m.comp (measurable_prodMk_left (x:=p)))).symm

end Model

end UV.OpticalMoment
