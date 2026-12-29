import UV.RelativisticFlightTowerOrders

/-! Positive real constant term, polynomial division at every order and connected subtractions. No infinite Taylor sum is taken. -/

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

open UV.FixedShell.Coeff
def series (vac:ℕ→Coeff):ℕ→Coeff
  | 0=>[Term.constant (Z M D)]
  | n+1=>vac (n+1)

def Conclusion (vac tested:ℕ→Coeff) (m:ℕ):Prop:=
  let B:=series M D vac
  let c:=Coeff.sum (B 0)
  let Q:=quotient c tested B
  0<c.re ∧ c.im=0 ∧ c≠0 ∧ Good (B m) ∧ Good (tested m) ∧ Good (Q m) ∧ Good (logarithm B m) ∧
    c*Coeff.sum (Q m)+(∑ i:Fin m,Coeff.sum (B (m-i.val))*Coeff.sum (Q i.val))=Coeff.sum (tested m) ∧
    ∀ F,Polynomial Q F→Good F ∧ ‖Coeff.sum F‖≤Coeff.weight F

theorem dressed_orders (t:w.tight μ) {vac tested:ℕ→Coeff}
    (h:∀ i,ElectricOrder M D w μ (vac (i+1)))
    (k:∀ i,ElectricOrder M D w μ (tested i)) (m:ℕ):
    Conclusion M D vac tested m:=by
  unfold Conclusion
  intro B c Q
  have z:=Term.good_const (Z M D)
  have l:0<(Term.constant (Z M D)).value.re:=by rw [Term.value_const,Complex.ofReal_re];exact D.box_pos ..
  have r:(Term.constant (Z M D)).value.im=0:=by rw [Term.value_const,Complex.ofReal_im]
  have a:c=(Term.constant (Z M D)).value:=by
    simp only [c,B,series,Coeff.sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have b:∀ i,Good (B i):=by
    rintro (_|i)
    · exact Coeff.singleton z
    · exact electric_good M D t (h i)
  have v:∀ i,Good (tested i):=fun i=>electric_good M D t (k i)
  have m₀:0<c.re:=a.symm ▸ l
  have e:c≠0:=fun g=>ne_of_gt m₀ (congrArg Complex.re g)
  obtain ⟨f,_,w₀,y,_⟩:=connected_recursion b v e m
  exact ⟨m₀,a.symm ▸ r,e,b _,v _,f,w₀,y,fun _ q=>finite_subtraction
    (fun i=>(connected_recursion b v e i).1) q⟩

def ports:=M.ports D.C.ν D.C.basis (D.film M)

theorem visits_orders {vac tested:ℕ→Coeff}
    (h:∀ i,ElectricOrder M D (ports M D) (portLaw State) (vac (i+1)))
    (k:∀ i,ElectricOrder M D (ports M D) (portLaw State) (tested i)) (m:ℕ):
    Conclusion M D vac tested m:=
  dressed_orders M D (M.spacetime_frame D.C.ν D.C.basis (D.film M)) h k m

end Visits
end Tower
end Model
end UV.OpticalMoment
