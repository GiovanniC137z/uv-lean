import UV.OpticalEndpointBundleUniformity

/-! The bound survives the actual sum over a positive trace-class preparation. Classical factors and normalization are separate from the joint absolute integral. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical
variable {n:ℕ}

variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {V:ℝ} {P Q:M.Ticket n} {F:M.Trial n→X→ℂ} {G:M.Trial n→Y→ℂ}

variable {I:Type} [Countable I] [DecidableEq I] (b:M.CarrierBasis I) (B:M.LiftData n)

open UV.FixedShell
def numerator (d:Preparation) (μ:Measure X) [SFinite μ] (F:M.Trial n→X→ℂ) : Term where
  base:=ℕ × (M.Trial n × X)
  μ:=Measure.count.prod ((M.trialLaw n).prod μ)
  val:=d.folded (M.insertionValue b B F)

theorem numerator_good {R₀:M.Path→ℝ} (a:M.Affordable R₀) (e:M.JointPiece R₀ μ F)
    (d:Preparation) : (M.numerator b B d μ F).good := by
  obtain ⟨D,g,r⟩:=M.magnetic_uniform a (M.determinantRate B)
  exact d.trace_bound (M.insertion_meas b B e) ⟨D,g,r b B rfl μ e⟩

theorem numerators_uniform {R₀:M.Path→ℝ} (a:M.Affordable R₀) (C:ℝ) (d:Preparation) :
    ∃ D:ℝ,0≤D ∧ ∀ {I:Type} [Countable I] [DecidableEq I] (b:M.CarrierBasis I)
      (B:M.LiftData n),M.determinantRate B=C→
      ∀ {Y:Type} [MeasurableSpace Y] (ν:Measure Y) [SFinite ν] {G:M.Trial n→Y→ℂ},
        M.JointPiece R₀ ν G→
        let W:=M.numerator b B d ν G
        W.good ∧ (∫ z,‖W.val z‖ ∂W.μ)≤D*(∑' i,‖d.v i‖^2) := by
  obtain ⟨D,g,r⟩:=M.magnetic_uniform a C
  refine ⟨D,g,?_⟩
  intro J _ _ c H h Z _ ρ _ A e W
  have y:=M.numerator_good c H a e d
  refine ⟨y,?_⟩
  change (∫ z:ℕ × M.Trial n × Z,‖d.folded (M.insertionValue c H A) z‖
      ∂Measure.count.prod ((M.trialLaw n).prod ρ))≤_
  have i:Integrable (d.folded (M.insertionValue c H A))
      (Measure.count.prod ((M.trialLaw n).prod ρ)):=y
  rw [integral_prod _ i.norm,integral_countable' i.norm.integral_prod_left,←tsum_mul_left]
  simp only [count_real_singleton,one_smul]
  refine Summable.tsum_le_tsum (fun j=>?_)
    (integrable_count_iff.mp i.norm.integral_prod_left).of_norm (d.trace.mul_left D)
  exact (r c H h ρ e (d.v j) (d.v j)).2.trans_eq (by ring)

end Model

end UV.OpticalMoment
