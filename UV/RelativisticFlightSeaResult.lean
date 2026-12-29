import UV.RelativisticFlightSeaCoefficient
import UV.RelativisticFlightSeaSpecies

/-! All finite electric orders at arbitrary finite real hopping. The charge-zero vacuum is common to every order. Division, connected logarithms and finite polynomial subtractions are performed after averaging. -/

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
variable (D:PairSpecies d)

open UV.FixedShell.Coeff
variable (p:Preparation)
def seaSeries (vac:ℕ→Coeff):ℕ→Coeff
  | 0=>[M.commonTerm D p]
  | n+1=>vac (n+1)

theorem dressed_orders (t:w.tight μ) {vac tested:ℕ→Coeff}
    (h:∀ i,M.ElectricOrder D p w μ (vac (i+1)))
    (k:∀ i,M.ElectricOrder D p w μ (tested i)) (m:ℕ):
    let B:=M.seaSeries D p vac
    let c:=Coeff.sum (B 0)
    let Q:=quotient c tested B
    0<c.re ∧ c.im=0 ∧ c≠0 ∧ Good (B m) ∧ Good (tested m) ∧ Good (Q m) ∧ Good (logarithm B m) ∧
      c*Coeff.sum (Q m)+(∑ i:Fin m,Coeff.sum (B (m-i.val))*Coeff.sum (Q i.val))=Coeff.sum (tested m) ∧
      ∀ F,Polynomial Q F→Good F ∧ ‖Coeff.sum F‖≤Coeff.weight F:=by
  intro B c Q
  obtain ⟨z,l,r⟩:=M.denominator D p
  have a:c=(M.commonTerm D p).value:=by
    simp only [c,B,seaSeries,Coeff.sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have b:∀ i,Good (B i):=by
    rintro (_|i)
    · exact Coeff.singleton z
    · exact M.electric_good D p t (h i)
  have v:∀ i,Good (tested i):=fun i=>M.electric_good D p t (k i)
  have m₀:0<c.re:=a.symm ▸ l
  have e:c≠0:=fun g=>ne_of_gt m₀ (congrArg Complex.re g)
  obtain ⟨f,_,w₀,y,_⟩:=connected_recursion b v e m
  exact ⟨m₀,a.symm ▸ r,e,b _,v _,f,w₀,y,fun _ q=>finite_subtraction
    (fun i=>(connected_recursion b v e i).1) q⟩

variable {J:Type} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (j:HilbertBasis J ℂ (fibre d))

def chargedModes:=M.ports (spinCount d) j (M.filmBasis d)

theorem carrier_flight_dressed_uv {vac tested:ℕ→Coeff}
    (h:∀ i,M.ElectricOrder D p (M.chargedModes j) (portLaw J) (vac (i+1)))
    (k:∀ i,M.ElectricOrder D p (M.chargedModes j) (portLaw J) (tested i)) (m:ℕ):
    let B:=M.seaSeries D p vac
    let c:=Coeff.sum (B 0)
    let Q:=quotient c tested B
    0<c.re ∧ c.im=0 ∧ c≠0 ∧ Good (B m) ∧ Good (tested m) ∧ Good (Q m) ∧ Good (logarithm B m) ∧
      c*Coeff.sum (Q m)+(∑ i:Fin m,Coeff.sum (B (m-i.val))*Coeff.sum (Q i.val))=Coeff.sum (tested m) ∧
      ∀ F,Polynomial Q F→Good F ∧ ‖Coeff.sum F‖≤Coeff.weight F:=
  M.dressed_orders D p (M.spacetime_frame (spinCount d) j (M.filmBasis d)) h k m

end Model

end UV.OpticalMoment
