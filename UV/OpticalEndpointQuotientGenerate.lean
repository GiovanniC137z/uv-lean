import UV.OpticalEndpointQuotientPhysical

/-! Generate the actual orbit word from list incidence and occupied configurations. The phase uses the radius at each port. A graph input specifies how factors are assembled and which photon labels pair. -/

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

variable {X Y C : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
  {n : ℕ} {a b : List (Fin n)} {ν : Measure Y} [SFinite ν]

def orbitGraph (D : Contraction L (M.constitutive.Base (Aug X) n × Y))
    (v u : (M.constitutive.Base (Aug X) n × Y)→D.ports→ℂ)
    (inc : M.constitutive.Graph (Aug X) n a b ν (D.probed v u).source)
    (left : exactList a) (right : exactList b) (μ : Measure X) [IsFiniteMeasure μ]
    (ends : List (Bundle n)) (O : Occupied C) (e : ℝ) (χ : boundedGauge)
    (t : (M.constitutive.Base (Aug X) n × Y)→D.ports→ℝ)
    (site : (M.constitutive.Base (Aug X) n × Y)→D.ports→C) : M.OrbitWord L where
  transverse:=
    { bare:=
        { n:=n,aux:=X,fractions:=μ,carrier:=Y,ν:=ν,F:=(D.probed v u).source,
          l:=a,r:=b,incidence:=inc,pairL:=left,pairR:=right }
      contacts:=ends }
  terms:=D
  bra:=v
  ket:=u
  wick:=rfl
  phaseAt x i:=O.orbitPhase M.δ M.sampleRadius e χ
    (⟨x.1.1.val (M.clip (t x i)),x.1.1.property _ (M.clip_in _)⟩,site x i)

theorem physical_graph (J : L ≃ₗᵢ[ℂ] R) (q : M.OrbitWord L) (w : Bool) (l : ℤ) (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ v u : NormalVector,
      let F:=M.constitutive.insertion l N ((q.physical J).applyWeight w).F (toStationary v) (toStationary u)
      let μ:=M.constitutive.polarLaw q.transverse.bare.n q.transverse.bare.fractions q.transverse.bare.ν
      Integrable F μ ∧ (∫ z,‖F z‖ ∂μ)≤‖v‖*(C*‖u‖) :=
  M.source_graph (q.physical J) w l N

end Model

end UV.OpticalMoment
