import UV.MarginEnergy

/-! Take the singular multiplier limit by Fatou without assuming the target exponential moment. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.RadialMargin
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.WeightedRadial UV.WeightedRadialSource UV.WeightedRadialCurvatureSource
local notation "μ" => radialMeasure
variable {r q A B δ ε E z : ℝ}


def term (δ B : ℝ) (f ψ : ℝ → ℝ) (r : ℝ) := exp (δ*B/r^2)*(f r*ψ r^2)

variable {f p : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f p) (S : RadialGroundState f q)
include D

theorem margin (hq : 0<q) (hd : 0<δ) (hd' : δ<1)
    (hz : 0<z) (heq : 2*S.energy*z^3=rate δ (q/action f p)) :
    let B := q/action f p
    Integrable (term δ B f S.state) μ ∧
    (∫ r,term δ B f S.state r ∂μ) ≤ 2*exp (δ*B/z) := by
  intro B
  let σ (n : ℕ) : ℝ := 1/(n+1:ℝ)
  let F (n : ℕ) (r : ℝ) := exp (δ*B/(r^2+σ n))*(f r*S.state r^2)
  have hh (n) := smoothed D S hq hd hd' hz heq (show 0<σ n by unfold σ;positivity)
  refine NonnegativeFatou.integrable_limit_of_bounded_integrals (u:=F)
    (by positivity) (fun n => (hh n).1) ?_ (fun n => (hh n).2) ?_ ?_ ?_
  · intro n
    filter_upwards [inside] with r hr
    exact mul_nonneg (exp_pos _).le (mul_nonneg (D.profile_positive r hr).le (sq_nonneg _))
  · exact ((show Measurable (fun r : ℝ => exp (δ*B/r^2)) by fun_prop).aemeasurable.mul
      (prob_int D S).aemeasurable).aestronglyMeasurable
  · filter_upwards [inside] with r hr
    exact mul_nonneg (exp_pos _).le (mul_nonneg (D.profile_positive r hr).le (sq_nonneg _))
  filter_upwards [inside] with r hr
  have hσ : Tendsto σ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := hσ.const_add (r^2)
  rw [add_zero] at ht
  exact ((tendsto_const_nhds.div ht (pow_ne_zero 2 hr.1.ne')).rexp).mul_const _

theorem lower_energy : (q/action f p)^2 ≤ S.energy := by
  have hi := (prob_int D S).const_mul ((q/action f p)^2)
  have h : ∀ᵐ r ∂μ,(q/action f p)^2*(f r*S.state r^2) ≤ weightedEnergyDensity f q S.state r := by
    filter_upwards [inside] with r hr
    have hf := D.profile_positive r hr
    have hA := action_positive D
    have ht : f r ≤ action f p := by
      have hc := (source_finite_action_bounds D ⟨hr.1.le,hr.2.le⟩).1
      exact hc.trans (mul_le_of_le_one_right hA.le (pow_le_one₀ hr.1.le hr.2.le))
    have hh : (q/action f p)^2*f r ≤ q^2*(f r)⁻¹ := by
      field_simp
      gcongr
    unfold weightedEnergyDensity
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (S.state r)),
      mul_nonneg hf.le (sq_nonneg (deriv S.state r))]
  have he := integral_mono_ae hi S.energy_integrable h
  rw [integral_const_mul,S.normalized,mul_one] at he
  exact he.trans_eq S.energy_identity

end UV.RadialMargin
