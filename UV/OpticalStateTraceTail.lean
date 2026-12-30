import UV.OpticalStateTraceTruncate
import UV.OpticalStateTraceContinuity

/-! The exact size of the discarded state tends to zero over finite sets. A single anchor makes every approximating preparation nonzero. -/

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

variable (d : Preparation)

theorem exact_tail (s : Finset ℕ) :
    IsLeast (costs (state d - state (partialState d s))) (lost d s) := by
  refine ⟨⟨ℕ,lost_cost d s⟩,?_⟩
  rintro C ⟨J,c⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ State
  have h := lost_sum d s
  have n : 0 ≤ lost d s :=
    (tsum_nonneg fun i => sq_nonneg ‖omitColumn d s i‖).trans_eq h.tsum_eq
  have p : diagonalTrace b (state d - state (partialState d s)) = (lost d s : ℂ) := by
    have k : Summable (fun i => ‖omitColumn d s i‖ * ‖omitColumn d s i‖) := by
      simpa only [pow_two] using h.summable
    rw [diagonalTrace_of_rank_series b _ _ k (residual_sum d s)]
    refine ((Complex.ofRealCLM.hasSum h).congr_fun ?_).tsum_eq
    intro i
    rw [inner_self_eq_norm_sq_to_K,Complex.ofRealCLM_apply,Complex.ofReal_pow]
    rfl
  have r : ‖diagonalTrace b (state d - state (partialState d s))‖ ≤ C :=
    (norm_tsum_le_tsum_norm (c.diagonal b).1).trans (c.diagonal b).2
  rwa [p,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg n] at r

theorem lost_zero : Tendsto (lost d) atTop (𝓝 0) := by
  have u : Tendsto (kept d) atTop atTop :=
    tendsto_atTop.2 fun s => (eventually_ge_atTop s).mono
      fun t h => h.trans (Finset.subset_insert _ _)
  have v : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, ‖d.v i‖^2)
      atTop (𝓝 (∑' i, ‖d.v i‖^2)) := d.trace.hasSum
  let b : ℝ := ∑' i, ‖d.v i‖^2
  have h : Tendsto (lost d) atTop (𝓝 (b - b)) :=
    (tendsto_const_nhds (x := b)).sub (v.comp u)
  rwa [sub_self] at h

theorem finite_approximation : Approaches atTop (partialState d) d :=
  ⟨state d,fun s => state (partialState d s),lost d,state_positive d,state_represents d,
    lost_zero d,fun s => ⟨state_positive _,state_represents _,(exact_tail d s).1⟩⟩

end UV.OpticalMoment.StateTrace
