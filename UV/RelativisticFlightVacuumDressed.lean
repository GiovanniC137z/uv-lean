import UV.RelativisticFlightVacuumCalibration
import UV.RelativisticFlightVacuumGenerator

/-! State the two conclusions separately on the same parameters. The common coefficient denominator at electric order zero and the real-charge semigroup are each treated in their own representation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay
variable (M:Model) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

variable (l:ℤ) (p:Preparation)

def RealVacuum:Prop:=
    (∀ j:ℤ,(realization M e h l j).Hamiltonian (bound M e h) ∧ ReducesNeutral M e h l j ∧
      ∀ x y:Block n,(realization M e h l j).graph (bound M e h) x y ↔
        HasDerivWithinAt (fun r=>evolve (realization M e h l j) (bound M e h) r x) (-y) (Ici 0) 0) ∧
    (∀ v:Model.State,v≠0→0<pure M e h l M.T v) ∧
    Summable (fun a=>‖entries M e h l p a‖) ∧
    HasSum (entries M e h l p) (vacuum M e h l p:ℂ) ∧
    0<vacuum M e h l p ∧ vacuum M e h l p≤exp (M.T*bound M e h)*(∑' i,‖p.v i‖^2)

theorem real_vacuum:RealVacuum M e h l p:=by
  obtain ⟨a,b⟩:=trace_absolute M e h l p
  exact ⟨fun j=>⟨self_adjoint M e h l j,neutral_evolution M e h l j,
    generator_iff (realization M e h l j) (bound M e h) (flight_trial M e h l j)⟩,
    fun v=>pure_pos M e h l M.T v M.ht.le,a,b,vacuum_positive M e h l p⟩

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

def FiniteOrders (D:PairSpecies n) : Prop:=
    ∀ {J:Type} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
      (j:HilbertBasis J ℂ (Model.fibre n)) {vac tested:ℕ→Coeff},
      (∀ i,M.ElectricOrder D p (M.chargedModes j) (portLaw J) (vac (i+1)))→
      (∀ i,M.ElectricOrder D p (M.chargedModes j) (portLaw J) (tested i))→∀ m:ℕ,
      let B:=M.seaSeries D p vac
      let c:=Coeff.sum (B 0)
      let Q:=quotient c tested B
      0<c.re ∧ c.im=0 ∧ c≠0 ∧ Good (B m) ∧ Good (tested m) ∧ Good (Q m) ∧ Good (logarithm B m) ∧
        c*Coeff.sum (Q m)+(∑ i:Fin m,Coeff.sum (B (m-i.val))*Coeff.sum (Q i.val))=Coeff.sum (tested m) ∧
        ∀ F,Polynomial Q F→Good F ∧ ‖Coeff.sum F‖≤Coeff.weight F

theorem orders (D:PairSpecies n):FiniteOrders M p D:=by
  intro J _ _ _ j vac tested a b m
  exact M.carrier_flight_dressed_uv D p j a b m

def JointResult:Prop:=
    M.admitsPair (speciesData M u l) ∧
    (∀ r∈interval,∀ w i j k m,(physicalLink M M.E.sub 0 h).val r w (i,k) (j,m)=
      if k= -m then (speciesData M u l).value r (M.momentum k) i j else 0) ∧
    FiniteOrders M p (speciesData M u l) ∧ RealVacuum M e h l p

theorem joint:JointResult M e h l p:=
  ⟨admitted_pair M u l,fun r a w=>same_hop M u r w h a l,orders M p _,real_vacuum M e h l p⟩

theorem carrier_flight_real_and_orders (g:ℝ):
    let A:=calibrated M g 0 (.inl rfl)
    let B:=calibrated M g 1 (.inr rfl)
    (Matches M g 0 A ∧ JointResult A e one_unit l p) ∧
    (Matches M g 1 B ∧ JointResult B e two_unit l p):=by
  intro A B
  exact ⟨⟨fit M g 0 (.inl rfl),joint A e one_unit l p⟩,
    fit M g 1 (.inr rfl),joint B e two_unit l p⟩

end UV.WilsonForm.FlightVacuum
