import UV.OpticalEndpointQuotientEdges

/-! A Wick presentation records the actual charged edge list and the bare transverse incidence. No integral, graph bound, spectral gap, or positivity of a prepared diagonal enters its fields. -/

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
open CircleClock UV.OmegaPolarization UV.FermionWick UV.MovingGauss
variable {L R : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

abbrev SourceGraph.domain {M : Model} (q : M.SourceGraph) :=
  M.constitutive.Base (Aug q.bare.aux) q.bare.n × q.bare.carrier

structure OrbitWord (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] where
  transverse : M.SourceGraph
  terms : Contraction L transverse.domain
  bra : transverse.domain → terms.ports → ℂ
  ket : transverse.domain → terms.ports → ℂ
  wick : (terms.probed bra ket).source=transverse.bare.F
  phaseAt : transverse.domain → terms.ports → ℝ

namespace OrbitWord
variable {M} (q : M.OrbitWord L) (J : L ≃ₗᵢ[ℂ] R)

def dressedGraph : M.constitutive.Shifting :=
  {q.transverse.bare with
    F:=q.terms.dressed J q.bra q.ket q.phaseAt
    incidence:=by
      rw [q.terms.dressed_value,q.wick]
      exact q.transverse.bare.incidence}

def physical : M.SourceGraph := ⟨q.dressedGraph J,q.transverse.contacts⟩

theorem same_source : q.physical J=q.transverse := by
  have e : q.dressedGraph J=q.transverse.bare := by
    simp only [dressedGraph,q.terms.dressed_value J q.bra q.ket q.phaseAt,q.wick]
  unfold physical
  change SourceGraph.mk (q.dressedGraph J) q.transverse.contacts = SourceGraph.mk q.transverse.bare q.transverse.contacts
  congr 1

theorem same_weight (w : Bool) :
    (q.physical J).applyWeight w=q.transverse.applyWeight w := by rw [q.same_source]

end OrbitWord

abbrev OrbitOrders (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] :=
  ℕ→List (M.OrbitWord L)
def descend (J : L ≃ₗᵢ[ℂ] R) (A : M.OrbitOrders L) : M.SourceOrders :=
  fun n=>(A n).map (fun q=>q.physical J)

theorem quotient_lists (J : L ≃ₗᵢ[ℂ] R) (A : M.OrbitOrders L) :
    M.descend J A=fun n=>(A n).map OrbitWord.transverse := by
  funext n
  exact List.map_congr_left fun q _=>q.same_source J

end Model

end UV.OpticalMoment
