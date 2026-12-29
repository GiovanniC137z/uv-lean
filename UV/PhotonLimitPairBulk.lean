import UV.PhotonLimitStationaryLaw
import UV.PhotonLimitSecondLimit

/-! The pair-bulk corollary. The same sequence and the same limiting photon law work for the two field comparisons, translations, reflection and every real transverse polarization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
set_option synthInstance.maxHeartbeats 200000

open Parameters Family Testing

def PairBulk (P:Parameters) (C q:ℝ):Prop:=
  ∃ G:Family P C q,∃ V:G.Process,∃ W:G.Average,
    (∀ n j f,(V.finite n j).state.char f=(G.S n).raw ((G.D n).T j) (packed (G.S n) f)/
      ((G.S n).Z ((G.D n).T j):ℂ)) ∧
    ((∀ n,Tendsto (G.D n).T atTop atTop ∧
      State.Weak (fun j=>(V.finite n j).state) (V.box n).state) ∧
    Tendsto (fun n=>(G.S n).R) atTop atTop ∧ State.Weak (fun n=>(V.box n).state) V.bulk.state) ∧
    (∀ᵐ ω ∂G.law.μ,∀ f,V.bulk.state.z ω (grad f)=0) ∧
    (∀ h g,(V.bulk.state.pull (Process.shiftTests h)).observe g=V.bulk.state.observe g) ∧
    (∀ f,G.law.mean (G.finalField f)=0 ∧ Between (δ C q) (maxwellForm f f) (‖G.finalField f‖^2)) ∧
    V.past.PositiveHistories V.future ∧
    (∀ v f g, Integrable (spectral (fun ξ=>W.physical ξ v) f g) ∧
      ⟪G.finalField (polar v f),G.finalField (polar v g)⟫=
        ∫ u,spectral (fun ξ=>W.physical ξ v) f g u) ∧
    (∀ᵐ u:Spatial ∂volume,u≠0 ∧ ∀ v:UnitVector Spatial,⟪u,v.val⟫=0→
      Spectral.Spectrum (W.physical u v.val) ‖u‖ (δ C q))

theorem pair_bulk_at {P:Parameters} {C q:ℝ} (h:P.Budget C) (e:δ C q<1):PairBulk P C q:=by
  obtain ⟨G⟩:=choose_family h e
  obtain ⟨V⟩:=G.process
  obtain ⟨W⟩:=G.average
  exact ⟨G,V,W,V.finite_normalization,V.ordered,V.bulk.transverse,V.stationary_law,
    G.maxwell_tests,V.magnetic_positive,W.spectral_form,W.spectrum⟩

theorem closing_uv_pair_bulk (P:Parameters):∃ C,P.Budget C ∧ ∀ q,δ C q<1→PairBulk P C q:=by
  obtain ⟨C,h⟩:=P.budget
  exact ⟨C,h,fun _ e=>pair_bulk_at h e⟩


end Cell
end UV.PhotonLimit
