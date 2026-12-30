import UV.OpticalStateTraceObserve

/-! A nuclear approximation of the preparation controls the error in an unnormalized coefficient with the original bilinear graph constant. -/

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

theorem trace_diff {ι J : Type} (b : HilbertBasis ι ℂ State)
    (B : State →L[ℂ] State) (hB : ‖B‖ ≤ D)
    (hp : ρ.IsPositive) (hq : σ.IsPositive) (rd : Represents d.v ρ) (re : Represents e.v σ)
    (c : NuclearCost J (ρ - σ) C) :
    ‖diagonalTrace b (B.adjoint * ρ) - diagonalTrace b (B.adjoint * σ)‖ ≤ D*C := by
  obtain ⟨i,g⟩ := d.nz
  letI : Nontrivial State := ⟨d.v i,0,g⟩
  have x := (((column_cost hp d.trace rd).sandwich B.adjoint 1).diagonal b).1.of_norm
  have y := (((column_cost hq e.trace re).sandwich B.adjoint 1).diagonal b).1.of_norm
  simp only [mul_one] at x y
  have l := (c.sandwich B.adjoint 1).diagonal b
  simp only [mul_one,norm_one,ContinuousLinearMap.adjoint.norm_map] at l
  have hC : 0 ≤ C := by
    obtain ⟨u,v,_,k,_⟩ := c
    exact le_trans (tsum_nonneg fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) k
  have s : diagonalTrace b (B.adjoint * ρ) - diagonalTrace b (B.adjoint * σ) =
      diagonalTrace b (B.adjoint * (ρ - σ)) := by
    simp only [diagonalTrace,mul_sub,sub_apply,inner_sub_right]
    exact (x.tsum_sub y).symm
  rw [s]
  exact (norm_tsum_le_tsum_norm l.1).trans (l.2.trans (mul_le_mul_of_nonneg_right hB hC))

variable [SFinite μ]
include A in
theorem variation (hD : 0 ≤ D)
    (h : ∀ v w, (∫ z, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D*‖w‖))
    (hp : ρ.IsPositive) (hq : σ.IsPositive) (rd : Represents d.v ρ) (re : Represents e.v σ)
    (hd : Integrable (d.folded F) (Measure.count.prod μ))
    (he : Integrable (e.folded F) (Measure.count.prod μ))
    {J : Type} (c : NuclearCost J (ρ - σ) C) :
    ‖(∫ z, d.folded F z ∂Measure.count.prod μ) -
      ∫ z, e.folded F z ∂Measure.count.prod μ‖ ≤ D*C := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ State
  obtain ⟨B,g,f⟩ := A.bounded hD h
  have r := trace_diff b B g hp hq rd re c
  rw [observe b B hp rd,observe b B hq re] at r
  rw [fold_eq d hd,fold_eq e he]
  simpa only [f] using r

end Ends

end UV.OpticalMoment.StateTrace
