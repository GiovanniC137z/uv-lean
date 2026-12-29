import UV.OpticalEndpointOrderedSections
import UV.OpticalEndpointOrderedLocalization
import UV.OpticalEndpointOrderedGround

/-! Ordered moving-depth conclusion for an arbitrary paid preparation. The graph estimate includes all closed and open strings, the same real-field denominator at zero charge and the fully expanded positive majorant. -/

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


open UV.FixedShell (Coeff)
open UV.SlabPhoton
open UV.FixedShell.Coeff

def orderedClaims (R:M.SlabState) (small:2*|M.g|<M.m) : Prop :=
  (∀ (I:Type) [Countable I] (b:HilbertBasis I ℝ NoiseSpace) (e:ℝ),
    let Z:=fun x:M.Path × (I→ℝ)=>M.realPartition x.1 (M.gauge b x) e
    Integrable Z (R.ρ.prod (white I)) ∧ 0<∫ x,Z x ∂R.ρ.prod (white I)) ∧
  (∀ p:M.Path,∀ k:Site,∀ i l:Bool,∀ s∈Icc (0:ℝ) M.T,∀ t∈Icc (0:ℝ) M.T,
      t≠s ∨ i≠l ∨ i=true →
      HasSum (fun r=>M.timeSlots.jet (M.field p (fun _=>1) k) l s r i t)
        (M.G p (fun _=>1) k i l t s)) ∧
  (∀ p:M.Path,M.inside p→
    HasSum (fun m:ℕ=>(M.modesLog p)^m/(m.factorial:ℂ)) (M.background p:ℂ)) ∧
  (∀ q:M.TimeSample,M.timeAbsolute R q=ENNReal.ofReal (M.timeTerm R small q).mass ∧
      M.timeAbsolute R q<⊤ ∧ M.fullAbsolute R q<⊤) ∧
  ∀ (vac tested:M.TimeOrders) (n:ℕ),
    let D:=M.timeReference R small vac
    let A:=M.timeGraphs R small tested
    let Q:=quotient (sum (D 0)) A D
    0<(sum (D 0)).re ∧ (sum (D 0)).im=0 ∧ Good (D n) ∧ Good (A n) ∧
    Good (Q n) ∧ Good (logarithm D n) ∧
    sum (D 0)*sum (Q n)+(∑ i:Fin n,sum (D (n-i.val))*sum (Q i.val))=sum (A n) ∧
    ∀ F, Polynomial Q F→Good F ∧ ‖sum F‖≤UV.FixedShell.Coeff.weight F

theorem ordered_complete (hb:M.E.b=0) (R:M.SlabState) (small:2*|M.g|<M.m) :
    M.orderedClaims R small := by
  refine ⟨fun _ _ b e=>M.maxwell_average R small b e,?_,M.signedCycles,?_,?_⟩
  · intro p k i l s hs t ht h
    exact M.timeSlots.neumann_exact (M.drive_c _ _ continuous_const)
      (M.ordered_price hb p (M.charged k) (fun _=>norm_one)) small l hs i ht h
  · intro q
    obtain ⟨e,h⟩:=M.time_graph R small q
    exact ⟨e,h,M.full_absolute R small q⟩
  · intro vac tested n D A Q
    obtain ⟨p,z,b,t,q,g,_,_,r,e⟩:=M.time_connected R small vac tested n
    exact ⟨p,z,b,t,q,g,r,e⟩

end Model

end UV.OpticalMoment
