import UV.LateFinishCross
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The two photon openings on a single locked sector plane. The raw
moments are integrated over the joint law before normalization. The two
components can coincide. No independence or Gaussianity is used. -/
noncomputable section
namespace UV.EditionTilt
open Filter MeasureTheory Real
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def tilt (μ : Measure Ω) (X W : Ω → ℝ) (u : ℝ) :=
  ∫ x, exp (u * X x) * W x ∂μ

def ExistsNear (μ : Measure Ω) (X W : Ω → ℝ) :=
  ∀ᶠ u : ℝ in 𝓝 0, Integrable (fun x => exp (u * X x) * W x) μ

/-- Two nearby finite Laplace integrals dominate the inserted mark. -/
theorem insert {X W : Ω → ℝ} (hx : AEStronglyMeasurable X μ)
    (h : ExistsNear μ X W) :
    Integrable (fun x => X x * W x) μ ∧
    HasDerivAt (tilt μ X W) (∫ x, X x * W x ∂μ) 0 := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp h
  have he := half_pos (half_pos hr)
  have hw : Integrable W μ := by simpa using h.self_of_nhds
  have ha : ‖r/2‖ < r := by rw [Real.norm_of_nonneg (half_pos hr).le]; linarith
  have hp := hball (y := r/2) (by simpa [Metric.mem_ball] using ha)
  have hn := hball (y := -(r/2)) (by simpa [Metric.mem_ball] using ha)
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := (0:ℝ)) (ε := r/2/2)
    (F := fun u x => exp (u * X x) * W x)
    (F' := fun u x => exp (u * X x) * X x * W x) he
    (h.mono fun _ hu => hu.aestronglyMeasurable) h.self_of_nhds
    (by simp; exact hx.mul hw.aestronglyMeasurable)
    (bound := fun x => (‖exp (r/2 * X x) * W x‖ + ‖exp (-(r/2) * X x) * W x‖)/(r/2/2))
    (Eventually.of_forall fun x u hu => by
      have a := abs_lt.mp (show |u| < r/2/2 by simpa [Metric.mem_ball] using hu)
      simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      rw [le_div_iff₀ he]
      have b : |X x| *(r/2/2) ≤ exp (|X x| *(r/2/2)) :=
        (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
      have c : exp (u*X x+|X x| *(r/2/2)) ≤ exp (r/2*X x)+exp (-(r/2)*X x) := by
        rcases le_total 0 (X x) with h0|h0
        · rw [abs_of_nonneg h0]
          apply le_add_of_le_of_nonneg _ (exp_pos _).le
          apply exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_right a.2.le h0]
        · rw [abs_of_nonpos h0]
          apply le_add_of_nonneg_of_le (exp_pos _).le
          apply exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonpos_right a.1.le h0]
      rw [exp_add] at c
      convert mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left b (exp_pos (u*X x)).le).trans c) (abs_nonneg (W x)) using 1 <;> ring)
    ((hp.norm.add hn.norm).div_const _)
    (Eventually.of_forall fun x u _ => by
      simpa using ((hasDerivAt_id' u).mul_const (X x)).exp.mul_const (W x))
  simpa [tilt] using d

end UV.EditionTilt
