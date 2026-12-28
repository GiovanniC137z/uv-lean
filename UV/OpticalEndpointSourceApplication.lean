import UV.OpticalEndpointSourceGlobal

/-! Both explicit boundary weights at the spinor exponents. Connected coefficients and elementary endpoint tests are taken with the same positive normal preparation. -/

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
variable (M : Model)
open CircleClock RadialCut
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

structure SourceGraph where
  bare : M.constitutive.Shifting
  contacts : List (Bundle bare.n)

def SourceGraph.applyWeight {M : Model} (q : M.SourceGraph) (w : Bool) :=
  M.constitutive.withBoundary w q.bare q.contacts

abbrev SourceOrders := ℕ→List M.SourceGraph
def withWeight (w : Bool) (A : M.SourceOrders) : M.constitutive.GraphOrders :=
  fun n=>(A n).map (fun q=>q.applyWeight w)

theorem source_graph (q : M.SourceGraph) (w : Bool) (l : ℤ) (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ v u : NormalVector,
      let F:=M.constitutive.insertion l N (q.applyWeight w).F (toStationary v) (toStationary u)
      let μ:=M.constitutive.polarLaw q.bare.n q.bare.fractions q.bare.ν
      Integrable F μ ∧ (∫ z,‖F z‖ ∂μ)≤‖v‖*(C*‖u‖) :=
  M.constitutive.weighted_graph (q.applyWeight w) l N

theorem constitutive_source (w : Bool) (l : ℤ) (N : ℕ) (d : Preparation)
    (vac tested : M.SourceOrders) (n : ℕ) :
    let D := M.constitutive.vacuumGraphs l N d (M.withWeight w vac)
    let A := M.constitutive.preparedGraphs l N d (M.withWeight w tested)
    let c := sum (D 0)
    let Q := quotient c A D
    0<c.re ∧ c.im=0 ∧ Good (D n) ∧ Good (A n) ∧ Good (Q n) ∧ Good (logarithm D n) ∧
      ‖sum (Q n)‖≤FixedShell.Coeff.weight (Q n) ∧ ‖sum (logarithm D n)‖≤FixedShell.Coeff.weight (logarithm D n) ∧
      c*sum (Q n)+(∑ i : Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
      ∀ R, Polynomial Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  exact M.constitutive.seam_optical_shifts l N d (M.withWeight w vac) (M.withWeight w tested) n

end Model

end UV.OpticalMoment
