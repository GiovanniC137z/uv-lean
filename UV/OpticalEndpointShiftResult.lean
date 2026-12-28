import UV.OpticalEndpointShiftSample

/-! Connected normalized electric coefficients with changing angular modes in the exact unscaled two-band model. -/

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


open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff
variable (hb:M.E.b=0) (small:2*|M.g|<M.m) (B:BundleGap) (d:B.Trace)

abbrev GappedOrders:=ℕ→List M.OrbitSample

def orbitForms (w:M.GappedOrders) (n:ℕ) : Coeff :=
  (w n).map fun q=>M.orbitTerm q B small d

include hb in
theorem orbit_finite (w:M.GappedOrders) (n:ℕ) : Good (M.orbitForms small B d w n) := by
  intro t ht
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
  exact M.orbit_trace q B hb small d

def referenceOrbit (vac:M.GappedOrders) : ℕ→Coeff
  | 0=>[M.gappedVacuum hb B d]
  | n+1=>M.orbitForms small B d vac (n+1)

theorem orbit_normalization (vac:M.GappedOrders) :
    (∀ n,Good (M.referenceOrbit hb small B d vac n)) ∧
    0<(sum (M.referenceOrbit hb small B d vac 0)).re ∧ (sum (M.referenceOrbit hb small B d vac 0)).im=0 := by
  constructor
  · intro n
    cases n with
    | zero => exact singleton (M.wind_finite hb B d)
    | succ n => exact M.orbit_finite hb small B d vac (n+1)
  · simp only [referenceOrbit,sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact M.wind_positive hb B d

theorem orbit_connected (vac tested : M.GappedOrders) (n : ℕ) :
    let D := M.referenceOrbit hb small B d vac
    let A := M.orbitForms small B d tested
    let c := sum (D 0)
    let Q := quotient c A D
    0<c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  intro D A c Q
  obtain ⟨b,p,z⟩:=M.orbit_normalization hb small B d vac
  have a:=M.orbit_finite hb small B d tested
  have nz : c≠0:=fun h=>ne_of_gt p (congrArg Complex.re h)
  obtain ⟨q,_,g,r,_⟩:=connected_recursion b a nz n
  exact ⟨p,z,b _,a _,q,g,abs_sum _,abs_sum _,r,
    fun _ u=>finite_subtraction (fun i=> (connected_recursion b a nz i).1) u⟩

theorem seam_moving_shifts (vac tested:M.unscaled.GappedOrders) (n:ℕ) :
    let U:=M.unscaled
    let D:=U.referenceOrbit hb small B d vac
    let A:=U.orbitForms small B d tested
    let Q:=quotient (sum (D 0)) A D
    (∀ q:U.OrbitSample,∃ C:ℝ,0≤C ∧ ∀ v w:B.Vector,
      Integrable (B.diagonal (B.translate q.displacement) (U.gappedGraph q B) v w)
        (Measure.count.prod (U.sectorLaw q)) ∧
      (∫ z,‖B.diagonal (B.translate q.displacement) (U.gappedGraph q B) v w z‖
        ∂Measure.count.prod (U.sectorLaw q))≤‖v‖*(C*‖w‖)) ∧
    0<(sum (D 0)).re ∧ (sum (D 0)).im=0 ∧ Good (D n) ∧ Good (A n) ∧
    Good (Q n) ∧ Good (logarithm D n) ∧
    ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  intro U D A Q
  obtain ⟨p,z,b,t,q,g,_,_,_,e⟩:=U.orbit_connected hb small B d vac tested n
  exact ⟨fun x=>U.orbit_sum x B hb small,p,z,b,t,q,g,e⟩

end Model

end UV.OpticalMoment
