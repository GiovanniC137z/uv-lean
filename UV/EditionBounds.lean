import Mathlib.MeasureTheory.Integral.Bochner.Set
import UV.PauliCutTwist

/-! Direct statements for the December 30 working revision of the UV manuscript.
The parameters in the cut are per-particle geo-momentum magnitudes. -/
open MeasureTheory Filter Set
open scoped Topology Real ComplexConjugate

namespace UV.Edition

/-- Introductory graph tail bound, for an increasing measurable exhaustion.
Integrability is required of the combined, prescribed integrand. -/
theorem exhaustion_error {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [Preorder ι] [(atTop : Filter ι).IsCountablyGenerated]
    {μ : Measure X} {I : X → F} (hI : Integrable I μ)
    {D : ι → Set X} (meas : ∀ r, MeasurableSet (D r)) (inc : Monotone D)
    (full : (⋃ r, D r) = univ) :
    (∀ r, ‖(∫ x, I x ∂μ) - ∫ x in D r, I x ∂μ‖ ≤ ∫ x in (D r)ᶜ, ‖I x‖ ∂μ) ∧
    Tendsto (fun r => ∫ x in (D r)ᶜ, ‖I x‖ ∂μ) atTop (𝓝 0) := by
  constructor
  · intro r
    rw [← integral_add_compl (meas r) hI, add_sub_cancel_left]
    exact norm_integral_le_integral_norm _
  · have h := tendsto_setIntegral_of_monotone meas inc hI.norm.integrableOn
    rw [full, Measure.restrict_univ] at h
    have g := (tendsto_const_nhds (x := ∫ x, ‖I x‖ ∂μ)).sub h
    rw [sub_self] at g
    refine g.congr' (Eventually.of_forall fun r => ?_)
    exact sub_eq_of_eq_add' (integral_add_compl (meas r) hI.norm).symm

/-- The paper's deterministic prediction and observation error budget. -/
theorem residual_interval {R O r o e b : ℝ} (hr : |R - r| ≤ e) (ho : |O - o| ≤ b) :
    max 0 (|R - O| - (e + b)) ≤ |r - o| ∧ |r - o| ≤ |R - O| + (e + b) := by
  have bound : |(R - O) - (r - o)| ≤ e + b := by
    rw [show (R - O) - (r - o) = (R - r) - (O - o) by ring]
    exact (abs_sub _ _).trans (add_le_add hr ho)
  have h := abs_le.mp ((abs_abs_sub_abs_le _ _).trans bound)
  exact ⟨max_le (abs_nonneg _) (by linarith [h.2]), by linarith [h.1]⟩

/-- Comparison at one matched transfer. No distributional assumption, ranking
of physical models, or independence of the error sources is used. -/
theorem matched_residual {P Q O p q o ep eq eo : ℝ} (hp : |P - p| ≤ ep)
    (hq : |Q - q| ≤ eq) (ho : |O - o| ≤ eo)
    (gap : |P - O| + (ep + eo) < |Q - O| - (eq + eo)) :
    |p - o| < |q - o| :=
  lt_of_le_of_lt (residual_interval hp ho).2
    (lt_of_lt_of_le gap ((le_max_right _ _).trans (residual_interval hq ho).1))

open PauliCut

/-- The fixed-S mass derivative for ω⋆ = √S/2 inside the open pair cut.
At zero shift use PauliCut.shifted_density_derivative on Ici 0. -/
theorem pauli_mass_derivative {m S v : ℝ} (hm : 0 < m) (hv : 0 < v)
    (hS : 4 * (m^2 + v) < S) (f k : ℂ) :
    let ω := Real.sqrt S / 2
    let B := beta m ω v;
    -16 * π^2 * ω^2 * B * deriv (fun t => twistedCut m ω t f k) v =
      (1 - B^2) * Complex.normSq f + 2 * (conj f * k).re +
      (1 + ω^2/m^2 * B^2) * Complex.normSq k := by
  have pos : 0 < S := by nlinarith
  have cut : m^2 + v < (Real.sqrt S / 2)^2 := by
    rw [div_pow, Real.sq_sqrt pos.le]
    linarith
  exact shifted_mass_identity hm (by positivity) hv cut f k

end UV.Edition
