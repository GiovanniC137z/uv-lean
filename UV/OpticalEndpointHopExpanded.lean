import UV.OpticalEndpointHopTapeIntegral
import UV.OpticalEndpointHopVacuum

/-! The integrated coefficient is equal in absolute mass to the explicit iterated sum over all unmarked lengths. Fractions and external time packets carry their actual finite integration measure. -/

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
open Hopping
open UV.FixedShell (Term Coeff)
open UV.FixedShell.Coeff
open ProbabilityTheory RadialCut
variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)
variable (small:2*|M.g|<M.m)

structure BareSample where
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
  incidence : M.Bare ((Fin d→Tape) × aux) n l r ν F
  pairL : exactList l
  pairR : exactList r

attribute [instance] BareSample.ma BareSample.mc BareSample.fa BareSample.fc

variable (q:M.BareSample)

def bareReading := M.integrand (M.attached 1 (M.constantPhase _)) q.F

def bareTerm (small:2*|M.g|<M.m) (q:M.BareSample) : Term :=
  letI:=M.strings_finite small
  letI:SFinite (carriers q.n q.ν):=Measure.prod.instSFinite
  letI:SFinite (tuples M.strings q.d):=inferInstance
  letI:SFinite ((tuples M.strings q.d).prod q.μ):=Measure.prod.instSFinite
  letI:SFinite (((tuples M.strings q.d).prod q.μ).prod (carriers q.n q.ν)):=Measure.prod.instSFinite
  { base:=M.Input ((Fin q.d→Tape) × q.aux) q.carrier q.n
    μ:=(f.charged M.ht).prod (((tuples M.strings q.d).prod q.μ).prod (carriers q.n q.ν))
    sf:=Measure.prod.instSFinite
    val:=M.bareReading q }

theorem bare_finite : (M.bareTerm f small q).good := by
  letI:=M.strings_finite small
  exact M.ground_joint f (M.bare_rule q.incidence) q.pairL q.pairR
    ((tuples M.strings q.d).prod q.μ) 1 (M.constantPhase _)

def bareAbsolute :=
  ∫⁻ p,M.lengthSum q.d (fun z=>∫⁻ x,∫⁻ y,‖(M.timeBill z:ℂ)*
    M.bareReading q (p,(z,x),y)‖ₑ ∂carriers q.n q.ν ∂q.μ) ∂f.charged M.ht

theorem literal_graph :
    M.bareAbsolute f q=ENNReal.ofReal (M.bareTerm f small q).mass ∧ M.bareAbsolute f q<⊤ := by
  letI:=M.strings_finite small
  letI:SFinite (carriers q.n q.ν):=Measure.prod.instSFinite
  letI:SFinite (tuples M.strings q.d):=inferInstance
  letI:SFinite ((tuples M.strings q.d).prod q.μ):=Measure.prod.instSFinite
  letI:SFinite (((tuples M.strings q.d).prod q.μ).prod (carriers q.n q.ν)):=Measure.prod.instSFinite
  suffices h:M.bareAbsolute f q=ENNReal.ofReal (M.bareTerm f small q).mass from
    ⟨h,h.trans_lt ENNReal.ofReal_lt_top⟩
  have m:Measurable (M.bareReading q):=
    M.integrand_m (M.attached_m 1 _) (M.bare_rule q.incidence).1
  rw [FixedShell.Term.mass,ofReal_integral_norm_eq_lintegral_enorm (M.bare_finite f small q)]
  change _=(∫⁻ z,‖M.bareReading q z‖ₑ ∂(f.charged M.ht).prod
    (((tuples M.strings q.d).prod q.μ).prod (carriers q.n q.ν)))
  rw [lintegral_prod _ m.enorm.aemeasurable]
  apply lintegral_congr
  intro p
  exact (M.absolute_stretches small (μ:=q.μ) (ν:=carriers q.n q.ν)
    (F:=fun u=>M.bareReading q (p,u)) (m.comp (measurable_prodMk_left (x:=p)))).symm

end Model

end UV.OpticalMoment
