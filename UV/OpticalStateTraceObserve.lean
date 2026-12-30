import UV.OpticalStateTraceCost
import UV.OpticalStateTracePath

/-! Represent the complex graph integral by the trace of the normal density against a bounded readout. The adjoint matches Lean's conjugate-first convention. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.MovingChargedDepth
open Product CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F : State → State → Z → ℂ} {ρ σ : State →L[ℂ] State}
  {d e : Preparation} {D C : ℝ}
open ContinuousLinearMap
namespace Ends
variable (A : Ends μ F)

include A in
theorem bounded (hD : 0 ≤ D)
    (h : ∀ v w, (∫ z, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖)) :
    ∃ B : State →L[ℂ] State, ‖B‖ ≤ D ∧ ∀ v w, ⟪B v,w⟫_ℂ = value μ F v w := by
  obtain ⟨B,hB⟩ := A.operator h
  refine ⟨B,B.opNorm_le_bound hD ?_,hB⟩
  intro x
  by_cases z : B x = 0
  · rw [z,norm_zero]; exact mul_nonneg hD (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  have p := (norm_integral_le_integral_norm (F x (B x)) (μ := μ)).trans (h x (B x))
  change ‖value μ F x (B x)‖ ≤ _ at p
  rw [←hB,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),pow_two] at p
  exact p.trans_eq (by ring)

theorem observe {ι : Type} (b : HilbertBasis ι ℂ State)
    (B : State →L[ℂ] State) (hp : ρ.IsPositive)
    (r : Represents d.v ρ) :
    diagonalTrace b (B.adjoint * ρ) = ∑' i, ⟪B (d.v i),d.v i⟫_ℂ := by
  have h : Summable (fun i => ‖d.v i‖ * ‖B.adjoint (d.v i)‖) := by
    apply (d.trace.mul_left ‖B.adjoint‖).of_nonneg_of_le (fun i => by positivity)
    intro i
    exact (mul_le_mul_of_nonneg_left (B.adjoint.le_opNorm (d.v i)) (norm_nonneg _)).trans_eq
      (by ring)
  have t := (reconstruct hp d.trace r).mul_left B.adjoint
  have a : HasSum (fun i => (innerSL ℂ (d.v i)).smulRight (B.adjoint (d.v i))) (B.adjoint * ρ) := by
    refine t.congr_fun fun i => ?_
    ext x
    simp
  rw [diagonalTrace_of_rank_series b _ _ h a]
  exact tsum_congr fun i => (adjoint_inner_right B _ _)

end Ends

end UV.OpticalMoment.StateTrace
