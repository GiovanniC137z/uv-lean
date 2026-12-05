import UV.BoundaryNoiseCoarea
import UV.PositiveRetardedRim
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The bound mode and the continuum of the positive normal comparison in
the same vacuum noise, paired in oriented frequency at fixed spatial momentum. -/
noncomputable section

open MeasureTheory Filter Set UV.RevisionSpectrum UV.SectorPlane
open scoped ContDiff Topology
namespace UV.BoundaryNoise

/-- The response modulus is evaluated along the true upper-frequency rim.
The separate term is the actual atom of the common spectral measure,
pulled back at both roots with their shell Jacobians. -/
theorem positive_boundary_vacuum_noise {β b M₂ : ℝ} (hβ : 0 < β) (hb : 0 < b) (hg : b < M₂)
    (k : Spatial) {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Real.pi * (∫ s, frequencyShellPair ‖k‖ f s ∂resumeBulkBoundaryMeasure β b M₂) =
      Real.pi * bulkResidue β b M₂ * frequencyShellPair ‖k‖ f (bulkPole β b M₂) +
      ∫ p : ℝ, retardedNoiseWeight β b M₂ (‖k‖^2) p * f p := by
  rw [frequency_shell_coarea hβ hb hg ‖k‖ hf hs]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  dsimp only
  rw [retarded_noise_density hβ (hb.trans hg).le (sq_nonneg ‖k‖)]
  by_cases hp : M₂ < p^2 - ‖k‖^2 <;> simp [continuumDensity, hp]

/-- A smooth frequency packet supported in the gap isolates the pole.
Every regular continuum contribution vanishes on this test, while the
full vacuum noise is strictly positive. -/
theorem bound_mode_noise_witness {β b M₂ : ℝ} (hβ : 0 < β) (hb : 0 < b) (hg : b < M₂)
    (k : Spatial) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ p, 0 ≤ f p) ∧
      (∀ p, retardedNoiseWeight β b M₂ (‖k‖^2) p * f p = 0) ∧
      0 < Real.pi * ∫ s, frequencyShellPair ‖k‖ f s ∂resumeBulkBoundaryMeasure β b M₂ := by
  let s := bulkPole β b M₂
  let freq := Real.sqrt (‖k‖^2 + s)
  let τ := Real.sqrt (‖k‖^2 + M₂)
  have hgap := bulkPole_unique hβ hg
  have hs : 0 < s := hb.trans hgap.1
  have hfreq : 0 < freq := Real.sqrt_pos.mpr (by positivity)
  have hτ : freq < τ := Real.sqrt_lt_sqrt (by positivity) (add_lt_add_left hgap.2.1 _)
  let B : ContDiffBump freq := ⟨(τ-freq)/4, (τ-freq)/2, by linarith, by linarith⟩
  have hzero (p : ℝ) : retardedNoiseWeight β b M₂ (‖k‖^2) p * B p = 0 := by
    rw [retarded_noise_density hβ (hb.trans hg).le (sq_nonneg ‖k‖)]
    split_ifs with hp
    · by_contra h
      have hn : B p ≠ 0 := (mul_ne_zero_iff.mp h).2
      have hmem : p ∈ Metric.ball freq B.rOut := B.support_eq ▸ hn
      rw [Metric.mem_ball, Real.dist_eq] at hmem
      change |p-freq| < (τ-freq)/2 at hmem
      have hpτ : |p| < τ := abs_lt.mpr ⟨by linarith [(abs_lt.mp hmem).1],by linarith [(abs_lt.mp hmem).2]⟩
      have hh := sq_lt_sq' (abs_lt.mp hpτ).1 (abs_lt.mp hpτ).2
      have hτsq : τ^2 = ‖k‖^2 + M₂ := Real.sq_sqrt (by linarith [sq_nonneg ‖k‖])
      linarith
    · simp
  refine ⟨B,B.contDiff,B.hasCompactSupport,B.nonneg',hzero,?_⟩
  rw [positive_boundary_vacuum_noise hβ hb hg k B.continuous B.hasCompactSupport]
  simp_rw [hzero, integral_zero, add_zero]
  apply mul_pos (mul_pos Real.pi_pos (bulkResidue_positive hβ hg))
  change 0 < (B freq + B (-freq)) / (2*freq)
  rw [B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)]
  exact div_pos (by linarith [B.nonneg' (-freq)]) (by positivity)

end UV.BoundaryNoise
