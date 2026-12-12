import UV.ShellHeatChart
import UV.ShellHeatFree

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

def orbit (t : ℝ) (k x : V n) := ∫ z, (K.p t x z:ℂ)*wave k (z-x) ∂μ n

theorem orbit_meas :
    Measurable (fun p : (ℝ × V n) × V n => orbit K p.1.1 p.1.2 p.2) := by
  unfold orbit
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f:=fun p : ((ℝ × V n) × V n) × V n =>
    (K.p p.1.1.1 p.1.2 p.2:ℂ)*wave p.1.1.2 (p.2-p.1.2))
  have hp := K.measurable.comp (by fun_prop : Measurable
    (fun p : ((ℝ × V n) × V n) × V n => (p.1.1.1,p.1.2,p.2)))
  exact ((Complex.continuous_ofReal.measurable.comp hp).mul (by unfold wave; fun_prop)).stronglyMeasurable

theorem orbit_norm (hx : x ∈ B n) (ht : 0 < T) (k : V n) : ‖orbit K T k x‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le (K.row ht x) ?_).trans_eq (K.mass T ht x hx)
  filter_upwards with z
  simp [wave_norm,abs_of_nonneg (K.pos T ht x z)]

theorem phase_le {ν : Measure (V n)} {f g : V n → ℝ} (hf : Integrable f ν)
    (hg : Integrable g ν) (hle : f ≤ᵐ[ν] g) (k x : V n) :
    ‖(∫ z, (g z:ℂ)*wave k (z-x) ∂ν) - (∫ z, (f z:ℂ)*wave k (z-x) ∂ν)‖ ≤
      (∫ z, g z ∂ν) - ∫ z, f z ∂ν := by
  have hi (a : V n → ℝ) (ha : Integrable a ν) :
      Integrable (fun z => (a z:ℂ)*wave k (z-x)) ν := by
    refine ha.norm.mono' (ha.ofReal.aestronglyMeasurable.mul
      (by unfold wave; fun_prop)) ?_
    filter_upwards with z
    simp [wave_norm]
  rw [← integral_sub (hi g hg) (hi f hf),← integral_sub hg hf]
  apply norm_integral_le_of_norm_le (hg.sub hf)
  filter_upwards [hle] with z hz
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,wave_norm,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hz)]
  exact le_rfl

theorem orbit_error (hx : x ∈ B n) (ht : 0 < T) (k : V n) :
    ‖orbit K T k x - (exp (-T*‖k‖^2):ℂ)‖ ≤ 2*(1-retained T x) := by
  have hi := free_int x ht
  have h₁ := phase_le (ν:=μ n) hi.restrict (K.row ht x) (by
    filter_upwards [aeB n] with z hz
    rw [free,norm_sub_rev,div_le_iff₀ (by unfold massG; positivity)]
    exact K.free_lower hx hz ht) k x
  rw [K.mass T ht x hx] at h₁
  have hb : MeasurableSet (B n) := measurableSet_closedBall
  have h₂ := phase_le (hi.indicator hb) hi (by
    filter_upwards with z
    by_cases h : z ∈ B n <;> simp [h, free_pos x z ht]) k x
  have he : (fun z => (((B n).indicator (free T x) z:ℝ):ℂ)*wave k (z-x)) =
      (B n).indicator (fun z => (free T x z:ℂ)*wave k (z-x)) := by
    funext z
    by_cases h : z ∈ B n <;> simp [h]
  rw [he,integral_indicator hb,integral_indicator hb,free_mass x ht,
    free_fourier x k ht,norm_sub_rev] at h₂
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ z, (free T x z:ℂ)*wave k (z-x) ∂μ n) _).trans
    (add_le_add h₁ h₂)

end UV.ShellHeat
