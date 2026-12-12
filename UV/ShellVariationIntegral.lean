import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! Sufficient local hypotheses to pass both source derivatives through
a fixed shell law. Apply separately to the matrix and its log determinant. -/
noncomputable section
namespace UV.ShellVariation
open MeasureTheory Real Set Filter
open scoped Topology

open Metric
variable {Ω E : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} {f g h : ℝ → Ω → E} {b c : Ω → ℝ}

theorem average_first (hf : ∀ z ∈ ball 0 ρ, Integrable (f z) ν)
    (hg : ∀ z ∈ ball 0 ρ, AEStronglyMeasurable (g z) ν)
    (hb : Integrable b ν) (hd : ∀ᵐ x ∂ν, ∀ z ∈ ball 0 ρ,
      HasDerivAt (fun s => f s x) (g z x) z ∧ ‖g z x‖ ≤ b x)
    {z : ℝ} (hz : z ∈ ball 0 ρ) :
    Integrable (g z) ν ∧ HasDerivAt (fun s => ∫ x, f s x ∂ν) (∫ x, g z x ∂ν) z := by
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=g) hε
    (Filter.Eventually.mono (show ∀ᶠ u in 𝓝 z, u ∈ ball (0:ℝ) ρ from isOpen_ball.mem_nhds hz)
      fun u hu => (hf u hu).aestronglyMeasurable)
    (hf z hz) (hg z hz) (hd.mono fun x hx u hu => (hx u (hs hu)).2) hb
    (hd.mono fun x hx u hu => (hx u (hs hu)).1)

theorem average_second (hr : 0 < ρ) (hf : ∀ z ∈ ball 0 ρ, Integrable (f z) ν)
    (hg : ∀ z ∈ ball 0 ρ, AEStronglyMeasurable (g z) ν)
    (hh : ∀ z ∈ ball 0 ρ, AEStronglyMeasurable (h z) ν)
    (hb : Integrable b ν) (hc : Integrable c ν)
    (hd : ∀ᵐ x ∂ν, ∀ z ∈ ball 0 ρ, HasDerivAt (fun s => f s x) (g z x) z ∧ ‖g z x‖ ≤ b x)
    (he : ∀ᵐ x ∂ν, ∀ z ∈ ball 0 ρ, HasDerivAt (fun s => g s x) (h z x) z ∧ ‖h z x‖ ≤ c x) :
    HasDerivAt (deriv (fun s => ∫ x, f s x ∂ν)) (∫ x, h 0 x ∂ν) 0 := by
  have H (u : ℝ) (hu : u ∈ ball 0 ρ) := average_first hf hg hb hd hu
  have H' := average_first (fun u hu => (H u hu).1) hh hc he (mem_ball_self hr)
  apply H'.2.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with u hu
  exact (H u hu).2.deriv

end UV.ShellVariation
