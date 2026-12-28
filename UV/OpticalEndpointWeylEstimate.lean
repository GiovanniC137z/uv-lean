import UV.OpticalEndpointWeylContraction

/-! The signed physical integrand is computed with paired kets and dual rows. Membership of the reference contraction in the optical graph rules suffices for both endpoint estimates. -/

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
open CircleClock
open UV.OmegaPolarization UV.FermionWick
variable {L R : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {n : ℕ} {a b : List (Fin n)} {ν : Measure Y} [SFinite ν]

theorem transported_rule (J : L ≃ₗᵢ[ℂ] R) (D : Contraction L (M.Base X n × Y))
    (h : M.Graph X n a b ν D.source) : M.Graph X n a b ν (D.chiral J) := by
  rw [D.signed J]
  exact h

theorem weyl_conserved (J : L ≃ₗᵢ[ℂ] R) (D : Contraction L (M.Base X n × Y))
    (h : M.Graph X n a b ν D.source) (u : exactList a) (z : exactList b)
    (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ φ : M.Phase X,∀ v w : RadialL2,∀ j : ℤ,
      Integrable (M.integrand (M.weight N φ v w j) (D.chiral J)) (M.ensemble n μ ν) ∧
      (∫ q,‖M.integrand (M.weight N φ v w j) (D.chiral J) q‖ ∂M.ensemble n μ ν)
        ≤‖v‖*(C*‖w‖) :=
  M.one_channel (M.graph_rule (M.transported_rule J D h)) u z μ N

theorem weyl_packet (J : L ≃ₗᵢ[ℂ] R) (D : Contraction L (M.Base X n × Y))
    (h : M.Graph X n a b ν D.source) (u : exactList a) (z : exactList b)
    (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ) (φ : M.Phase X) {v w : ℤ→RadialL2}
    (f : packet v) (g : packet w) :
    Integrable (M.superposition N φ v w (D.chiral J)) (M.fullLaw n μ ν) :=
  M.all_channels (M.graph_rule (M.transported_rule J D h)) u z μ N φ f g

theorem weyl_shifted (J : L ≃ₗᵢ[ℂ] R) (D : Contraction L (M.Base (Aug X) n × Y))
    (h : M.Graph (Aug X) n a b ν D.source) (u : exactList a) (z : exactList b)
    (μ : Measure X) [IsFiniteMeasure μ] (l : ℤ) (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ v w : NormalVector,
      Integrable (M.insertion l N (D.chiral J) (toStationary v) (toStationary w)) (M.polarLaw n μ ν) ∧
      (∫ q,‖M.insertion l N (D.chiral J) (toStationary v) (toStationary w) q‖ ∂M.polarLaw n μ ν)
        ≤‖v‖*(C*‖w‖) :=
  M.weighted_graph
    {n:=n,aux:=X,fractions:=μ,carrier:=Y,ν:=ν,F:=D.chiral J,l:=a,r:=b,
      incidence:=M.transported_rule J D h,pairL:=u,pairR:=z} l N

end Model

end UV.OpticalMoment
