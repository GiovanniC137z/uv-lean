import UV.RadialSingletCritical
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Gaussian angular integration at two equal radii on the 247-sphere.
Here x = (1-cos θ)/2 is the squared chord in units of the diameter. -/

noncomputable section
open MeasureTheory Set Real Filter
namespace UV.RadialSinglet

private abbrev a : ℝ := 247 / 2
private abbrev b : ℝ := 245 / 2
private def chordWeight (v x : ℝ) : ℝ :=
  x ^ b * (1-x) ^ b * exp (-(v*x))

private theorem chordWeight_cont (v : ℝ) : Continuous (chordWeight v) := by
  unfold chordWeight
  fun_prop (disch := first | right; norm_num [b] | positivity)

private theorem chordWeight_nonneg (v : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ chordWeight v x :=
  mul_nonneg (mul_nonneg (rpow_nonneg hx.1 _) (rpow_nonneg (sub_nonneg.2 hx.2) _)) (exp_pos _).le

def angularGaussian (v : ℝ) : ℝ := ∫ θ in (0:ℝ)..π, sin θ ^ 246 * exp (-v*((1-cos θ)/2))

/-- Exact change of variables in the surface-angle integral, with both endpoints. -/
theorem angularGaussian_chord (v : ℝ) :
    angularGaussian v = 2 ^ 246 * ∫ x in (0:ℝ)..1, chordWeight v x := by
  let f := fun θ : ℝ => (1-cos θ)/2
  have hd (θ : ℝ) : HasDerivAt f (sin θ/2) θ := by
    simpa [f] using ((hasDerivAt_cos θ).const_sub 1).div_const 2
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π) (g:=chordWeight v)
    (fun θ _ => hd θ) (by fun_prop) (chordWeight_cont v)
  have hf₀ : f 0 = 0 := by simp [f]
  have hfπ : f π = 1 := by norm_num [f]
  rw [hf₀,hfπ] at h
  rw [←h,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le pi_pos.le] at hθ
  have hs := sin_nonneg_of_mem_Icc hθ
  have hx : 0 ≤ f θ := div_nonneg (sub_nonneg.2 (cos_le_one _)) (by norm_num)
  have h1 : 0 ≤ 1-f θ := by dsimp [f]; linarith [neg_one_le_cos θ]
  have he : f θ * (1-f θ) = (sin θ/2)^2 := by dsimp [f]; nlinarith [sin_sq_add_cos_sq θ]
  have hp : (f θ)^b * (1-f θ)^b = (sin θ/2)^245 := by
    rw [←mul_rpow hx h1,he,←rpow_natCast (sin θ/2) 2,←rpow_mul (by positivity)]
    norm_num [b]
  change _ = _ * ((f θ ^ b * (1-f θ)^b * _) * _)
  rw [hp]
  dsimp [f]
  ring_nf

private def chordMass (v : ℝ) : ℝ := ∫ x in (0:ℝ)..1, chordWeight v x

private theorem chordMass_upper {v : ℝ} (hv : 0 ≤ v) :
    chordMass v ≤ (exp 1 * Gamma a) * (1+v)^(-a) := by
  let g := fun x : ℝ => x^b * exp (-(v*x))
  have hc : Continuous g := by dsimp [g]; fun_prop (disch := first | right; norm_num [b] | positivity)
  have hh : chordMass v ≤ ∫ x in (0:ℝ)..1, g x := by
    apply intervalIntegral.integral_mono_on zero_le_one ((chordWeight_cont _).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro x hx
    unfold chordWeight
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (rpow_nonneg hx.1 _)
      (rpow_le_one (sub_nonneg.2 hx.2) (by linarith [hx.1]) (by norm_num [b]))) (exp_pos _).le
  have hg : ENNReal.ofReal (∫ x in (0:ℝ)..1, g x) = directionalSchwingerLine a v := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal ((hc.intervalIntegrable 0 1).1.mono_set Ioo_subset_Ioc_self) ?_]
    · unfold directionalSchwingerLine directionalSchwingerWeight
      simp only [g,show a-1=b by norm_num [a,b], mul_comm v]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (rpow_nonneg hx.1.le _) (exp_pos _).le
  have H := (directionalSchwingerLine_compare (by norm_num [a] : 0<a) hv).2
  rw [←hg,directionalSchwingerUpper,←ENNReal.ofReal_mul
    (mul_nonneg (exp_pos _).le (Gamma_pos_of_pos (by norm_num [a])).le)] at H
  exact hh.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (exp 1 * Gamma a) * (1+v)^(-a))).1 H)

private theorem chordMass_lower {v : ℝ} (hv : 0 ≤ v) :
    ((1/2:ℝ)^b * exp (-1) * (1/2:ℝ)^a / a) * (1+v)^(-a) ≤ chordMass v := by
  let R := (1/2:ℝ)/(1+v)
  let C := (1/2:ℝ)^b * exp (-1)
  have h1 : 0 < 1+v := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hhalf : R ≤ 1/2 := by dsimp [R]; rw [div_le_iff₀ h1]; linarith
  have hR1 : R ≤ 1 := by linarith
  have hsmall : (∫ x in (0:ℝ)..R, C*x^b) ≤ ∫ x in (0:ℝ)..R, chordWeight v x := by
    have hf : Continuous (fun x : ℝ => C*x^b) :=
      continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by norm_num [b])))
    apply intervalIntegral.integral_mono_on hR.le (hf.intervalIntegrable _ _) ((chordWeight_cont _).intervalIntegrable _ _)
    intro x hx
    have hxv : v*x ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left hx.2 h1.le
      have he : (1+v)*R = 1/2 := by dsimp [R]; field_simp
      rw [he] at hh
      nlinarith [hx.1]
    have hc := mul_le_mul (rpow_le_rpow (by norm_num : (0:ℝ)≤1/2) (by linarith [hx.2] : 1/2 ≤ 1-x)
      (by norm_num [b])) (exp_le_exp.2 (neg_le_neg hxv)) (exp_pos _).le
      (rpow_nonneg (by linarith [hx.2] : 0 ≤ 1-x) b)
    calc
      _ = x^b * C := mul_comm _ _
      _ ≤ _ := by simpa only [C,chordWeight,mul_assoc] using mul_le_mul_of_nonneg_left hc (rpow_nonneg hx.1 b)
  have hlarge : (∫ x in (0:ℝ)..R, chordWeight v x) ≤ chordMass v :=
    intervalIntegral.integral_mono_interval le_rfl hR.le hR1
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => chordWeight_nonneg v ⟨hx.1.le,hx.2⟩)
      ((chordWeight_cont _).intervalIntegrable _ _)
  have HE : (∫ x in (0:ℝ)..R, C*x^b) =
      ((1/2:ℝ)^b * exp (-1) * (1/2:ℝ)^a / a) * (1+v)^(-a) := by
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num [b])),show b+1=a by norm_num [a,b],
      zero_rpow (by norm_num [a]),sub_zero,show R^a = (1/2:ℝ)^a / (1+v)^a from div_rpow (by norm_num : (0:ℝ) ≤ 1/2) h1.le a,
      rpow_neg h1.le]
    dsimp [C]
    ring
  exact HE ▸ hsmall.trans hlarge

/-- The full polar-angle integral has the exponent (248-1)/2, uniformly
from coincident radii down to a narrow angular cap. -/
theorem angularGaussian_bounds :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ v ≥ 0,
      l * (1+v)^(-(247/2:ℝ)) ≤ angularGaussian v ∧
      angularGaussian v ≤ u * (1+v)^(-(247/2:ℝ)) := by
  let l : ℝ := (1/2:ℝ)^b * exp (-1) * (1/2:ℝ)^a / a
  let u := exp 1 * Gamma a
  have hl : 0 < l := by dsimp [l,a,b]; positivity
  have hu : 0 < u := mul_pos (exp_pos _) (Gamma_pos_of_pos (by norm_num [a]))
  refine ⟨2^246*l,2^246*u,by positivity,by positivity,?_⟩
  intro v hv
  rw [angularGaussian_chord,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (chordMass_lower hv) (by positivity),
    mul_le_mul_of_nonneg_left (chordMass_upper hv) (by positivity)⟩

end UV.RadialSinglet
