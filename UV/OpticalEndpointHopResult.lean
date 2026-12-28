import UV.OpticalEndpointHopPhysical
import UV.OpticalEndpointHopReversal
import UV.OpticalEndpointGapResult

/-! The moving charged ground proposition. The order is arbitrary and finite, whereas each of the unmarked lengths is summed to infinity. Quotients and connected subtractions follow the common normalization. -/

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

abbrev BareOrders := ℕ→List M.BareSample

def bareGraphs (w:M.BareOrders) (n:ℕ) : Coeff :=
  (w n).map (M.bareTerm f small)

theorem bare_graphs_good (w:M.BareOrders) (n:ℕ) : Good (M.bareGraphs f small w n) := by
  intro t ht
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
  exact M.bare_finite f small q

def referenceGraphs (w:M.BareOrders) : ℕ→Coeff
  | 0=>[M.bareVacuum f]
  | n+1=>M.bareGraphs f small w (n+1)

theorem reference_positive (w:M.BareOrders) :
    (∀ n,Good (M.referenceGraphs f small w n)) ∧
    1≤(sum (M.referenceGraphs f small w 0)).re ∧ (sum (M.referenceGraphs f small w 0)).im=0 := by
  constructor
  · intro n
    cases n with
    | zero => exact singleton (M.bare_vacuum_good f)
    | succ n => exact M.bare_graphs_good f small w (n+1)
  · simp only [referenceGraphs,sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact M.bare_vacuum_positive f

theorem frequencies (vac tested : M.BareOrders) (n : ℕ) :
    let D := M.referenceGraphs f small vac
    let A := M.bareGraphs f small tested
    let c := sum (D 0)
    let Q := quotient c A D
    1≤c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  intro D A c Q
  obtain ⟨b,p,z⟩:=M.reference_positive f small vac
  have t:=M.bare_graphs_good f small tested
  have nz : c≠0:=fun h=>ne_of_gt (zero_lt_one.trans_le p) (congrArg Complex.re h)
  obtain ⟨q,_,g,r,_⟩:=connected_recursion b t nz n
  exact ⟨p,z,b _,t _,q,g,abs_sum _,abs_sum _,r,
    fun _ u=>finite_subtraction (fun i=> (connected_recursion b t nz i).1) u⟩

theorem seam_moving_frequencies (hb:M.E.b=0) (vac tested:M.unscaled.BareOrders) (n:ℕ) :
    let U:=M.unscaled
    let D:=U.referenceGraphs f small vac
    let A:=U.bareGraphs f small tested
    let Q:=quotient (sum (D 0)) A D
    (∀ p:M.Path,∀ k:Site,∀ i l:Bool,∀ s∈Icc (0:ℝ) M.T,∀ t∈Icc (0:ℝ) M.T,
      t≠s ∨ i≠l ∨ i=true →
      HasSum (fun r=>U.jet (U.field p (fun _=>1) k) l s r i t) (U.G p (fun _=>1) k i l t s)) ∧
    (∀ q:U.BareSample,U.bareAbsolute f q=ENNReal.ofReal (U.bareTerm f small q).mass ∧
      U.bareAbsolute f q<⊤) ∧
    1≤(sum (D 0)).re ∧ (sum (D 0)).im=0 ∧ Good (D n) ∧ Good (A n) ∧
    Good (Q n) ∧ Good (logarithm D n) ∧
    ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  intro U D A Q
  obtain ⟨p,z,b,t,q,g,_,_,_,e⟩:=U.frequencies f small vac tested n
  exact ⟨fun x k i l _ hs _ ht=>M.scalar_inverse hb small x k i l hs ht,
    U.literal_graph f small,p,z,b,t,q,g,e⟩

end Model

end UV.OpticalMoment
