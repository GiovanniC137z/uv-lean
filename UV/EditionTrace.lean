import UV.OpticalStateTraceCost
import UV.OpticalStateTraceStability

/-! The trace norm in the nuclear decomposition convention. Taking the
infimum uses no positivity of the signed difference and no minimizing basis. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace UV.OpticalMoment.StateTrace

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open UV.ChargedBridge UV.SeamResummed UV.MovingChargedDepth
open ContinuousLinearMap

set_option maxHeartbeats 1200000

theorem sub_nuclear_expansion {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →L[ℂ] H}
    {x y : ℕ → H}
    (hx : Summable (fun i => ‖x i‖^2)) (hy : Summable (fun i => ‖y i‖^2))
    (ha : HasSum (fun i => (innerSL ℂ (x i)).smulRight (x i)) A)
    (hb : HasSum (fun i => (innerSL ℂ (y i)).smulRight (y i)) B) :
    NuclearCost (ℕ ⊕ ℕ) (A - B) ((∑' i, ‖x i‖^2) + (∑' i, ‖y i‖^2)) := by
  let u := Sum.elim x y
  let v := Sum.elim x (fun j => -y j)
  have q : HasSum (fun i => ‖u i‖ * ‖v i‖)
      ((∑' j, ‖x j‖ ^ 2) + (∑' j, ‖y j‖ ^ 2)) := by
    apply HasSum.sum
    · simpa [u,v,pow_two,Function.comp_def] using hx.hasSum
    · simpa [u,v,pow_two,Function.comp_def] using hy.hasSum
  refine ⟨u,v,q.summable,q.tsum_eq.le,?_⟩
  rw [sub_eq_add_neg]
  apply HasSum.sum
  · exact ha
  · apply hb.neg.congr_fun
    intro i
    ext z
    simp [u,v]

variable {ρ σ : State →L[ℂ] State} {d e : Preparation}

/-- A signed difference has a genuine nuclear expansion, even when neither
state dominates the other. Negation only affects the right-hand vector. -/
theorem difference_costs (hp : ρ.IsPositive) (hq : σ.IsPositive)
    (rd : Represents d.v ρ) (re : Represents e.v σ) :
    (costs (ρ - σ)).Nonempty ∧ BddBelow (costs (ρ - σ)) := by
  constructor
  · exact ⟨_, ℕ ⊕ ℕ, sub_nuclear_expansion d.trace e.trace
      (reconstruct hp d.trace rd) (reconstruct hq e.trace re)⟩
  · refine ⟨0, ?_⟩
    rintro C ⟨J,x,y,_,h,_⟩
    exact le_trans (tsum_nonneg fun j => mul_nonneg (norm_nonneg _) (norm_nonneg _)) h

/-- L¹ stability with the trace norm defined by the infimum over all
nuclear decomposition budgets. This controls the unnormalized graph. -/
theorem Ends.trace_norm_stability {Z : Type} [MeasurableSpace Z]
    {μ : Measure Z} [SFinite μ] {F : State → State → Z → ℂ}
    (A : Ends μ F) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ v w, (∫ z, ‖F v w z‖ ∂μ) ≤ ‖v‖ * (D * ‖w‖))
    (hp : ρ.IsPositive) (hq : σ.IsPositive) (rd : Represents d.v ρ) (re : Represents e.v σ)
    (hd : Integrable (d.folded F) (Measure.count.prod μ))
    (he : Integrable (e.folded F) (Measure.count.prod μ)) :
    (∫ z, ‖Ends.kernel d F z - Ends.kernel e F z‖ ∂μ) ≤ D * sInf (costs (ρ - σ)) := by
  obtain ⟨a,_⟩ := difference_costs hp hq rd re
  rcases hD.eq_or_lt with rfl | p
  · obtain ⟨C,J,c⟩ := a
    simpa only [zero_mul] using A.stability le_rfl h hp hq rd re hd he c
  rw [mul_comm D, ← div_le_iff₀ p]
  refine le_csInf a ?_
  rintro C ⟨J,c⟩
  rw [div_le_iff₀ p, mul_comm C]
  exact A.stability p.le h hp hq rd re hd he c

end UV.OpticalMoment.StateTrace
