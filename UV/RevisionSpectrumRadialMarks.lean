import UV.ThermalPairDepth
import UV.RevisionPhotonGaussian

/-! Uniform high-frequency decay from the two geometric readouts, including
the inverse-square growth of the varied determinant on the minimizing
surface and the inverse-cubic decay of the radial preparation. -/
noncomputable section
namespace UV.RevisionSpectrum
open Real MeasureTheory Set Filter
open scoped Topology NNReal

/-- Squared inverse-depth growth is absorbed with a strict cubic margin.
The bound is uniform over all positive depths. -/
theorem radial_quadratic_absorption {A C r : ℝ} (hA : 0<A) (hC : 0≤C) (hr : 0<r) :
    exp (C/r^2) ≤ exp (C*(2*C/A)^2)*exp ((A/2)/r^3) := by
  rw [←exp_add,exp_le_exp]
  let y := r⁻¹
  let M := 2*C/A
  have hy : 0≤y := inv_nonneg.mpr hr.le
  have hM : 0≤M := div_nonneg (by positivity) hA.le
  have bound : C*y^2 ≤ C*M^2 + (A/2)*y^3 := by
    by_cases h : y≤M
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 2) hC).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (pow_nonneg hy _)))
    · have c : C ≤ (A/2)*y := by
        have l := (div_lt_iff₀ hA).mp (lt_of_not_ge h)
        linarith
      calc C*y^2 ≤ ((A/2)*y)*y^2 := mul_le_mul_of_nonneg_right c (sq_nonneg y)
           _ = (A/2)*y^3 := by ring
           _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hC (sq_nonneg M))
  simpa only [M,y,div_eq_mul_inv,inv_pow] using bound

/-- All inverse moments of the actual marked-determinant majorant are
finite under the manuscript's radial tip bound. -/
theorem two_mark_radial_moments {A C K δ : ℝ} (hA : 0<A) (hC : 0≤C) (hK : 0≤K) (hδ : 0<δ)
    (w : ℝ→ℝ) (hw : IntegrableOn w (Ioc 0 1)) (hw0 : ∀ r∈Ioc 0 1, 0≤w r)
    (tip : ∀ r∈Ioc 0 1, r≤δ → w r≤K*r^4*exp (-A/r^3)) (L n : ℕ) :
    IntegrableOn (fun r => w r*exp (C/r^2)*(1+r⁻¹^L)*r⁻¹^n) (Ioc 0 1) := by
  have moment (j : ℕ) : IntegrableOn (fun r => w r*exp (C/r^2)*r⁻¹^j) (Ioc 0 1) :=
    ThermalPair.thermal_depth_moments (B:=A/2) (by linarith) (by positivity) hK hδ
      (Z₀:=exp (C*(2*C/A)^2)) (exp_pos _).le w (fun r => exp (C/r^2))
      hw hw0 tip (by fun_prop) (fun r hr => ⟨(exp_pos _).le,radial_quadratic_absorption hA hC hr.1⟩) j
  exact ((moment n).add (moment (L+n))).congr (.of_forall fun r => by
    simp only [Pi.add_apply,pow_add]
    ring)

/-- At nonnegative squared external momentum, each pair of readouts
supplies an explicit factorial bound against the inverse radial moments.
Signed marked kernels are allowed. -/
theorem two_mark_depth_decay {x a : ℝ} (hx : 0≤x) (ha : 0≤a) (n : ℕ)
    (W F : ℝ→ℝ) (hW : ∀ r∈Ioc 0 1,0≤W r) (hW₀ : IntegrableOn W (Ioc 0 1))
    (hWn : IntegrableOn (fun r => W r*r⁻¹^(2*n)) (Ioc 0 1))
    (meas : AEStronglyMeasurable F (volume.restrict (Ioc 0 1)))
    (mark : ∀ r∈Ioc 0 1, |F r| ≤ W r * exp (-(2*r*sqrt (x+a)))) :
    IntegrableOn F (Ioc 0 1) ∧ (x+a)^n * |∫ r in Ioc 0 1, F r| ≤
      ((2*n).factorial:ℝ)/2^(2*n) * ∫ r in Ioc 0 1, W r*r⁻¹^(2*n) := by
  let t := sqrt (x+a)
  let M : ℝ := ((2*n).factorial:ℝ)/2^(2*n)
  have hxa := add_nonneg hx ha
  have ht : 0≤t := sqrt_nonneg _
  have power : (x+a)^n = t^(2*n) := by rw [pow_mul,sq_sqrt hxa]
  have fi : IntegrableOn F (Ioc 0 1) := hW₀.mono' meas (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (mark r hr).trans (mul_le_of_le_one_right (hW r hr)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith [hr.1]) ht)))))
  refine ⟨fi,?_⟩
  have bound (r) (hr : r∈Ioc 0 1) :
      (x+a)^n * |F r| ≤ M*(W r*r⁻¹^(2*n)) := by
    have budget := UV.pow_mul_exp_neg_le (show 0<2*r by linarith [hr.1]) ht (2*n)
    calc (x+a)^n*|F r| ≤ t^(2*n)*(W r*exp (-(2*r*t))) := by
          rw [power]; exact mul_le_mul_of_nonneg_left (mark r hr) (pow_nonneg ht _)
         _ = W r*(t^(2*n)*exp (-(2*r*t))) := by ring
         _ ≤ W r*(((2*n).factorial:ℝ)/(2*r)^(2*n)) := mul_le_mul_of_nonneg_left budget (hW r hr)
         _ = _ := by dsimp [M]; rw [mul_pow]; simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]; ring
  have ib := integral_mono_ae (fi.norm.const_mul ((x+a)^n)) (hWn.const_mul M)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => bound r hr)
  rw [integral_const_mul,integral_const_mul] at ib
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F) (pow_nonneg hxa _)).trans ib

/-- The connected response of one real photon mode has the full rapid
decay estimate after both marks have been bounded by their genuine
depth factors. The Fourier coordinate uses its free variance 1/(x+a). -/
theorem weighted_photon_rapid_bound {x a : ℝ} (hx : 0<x) (ha : 0≤a) (n : ℕ)
    (W F : ℝ→ℝ) (hW : ∀ r∈Ioc 0 1,0≤W r) (hW₀ : IntegrableOn W (Ioc 0 1))
    (hWn : IntegrableOn (fun r => W r*r⁻¹^(2*n)) (Ioc 0 1))
    (meas : AEStronglyMeasurable F (volume.restrict (Ioc 0 1)))
    (mark : ∀ r∈Ioc 0 1, |F r| ≤ W r * exp (-(2*r*sqrt (x+a))))
    (D D₁ D₂ : ℝ→ℝ) (d₁ : ∀ y, HasDerivAt D (D₁ y) y) (d₂ : ∀ y, HasDerivAt D₁ (D₂ y) y) :
    let v : ℝ≥0 := ⟨(x+a)⁻¹,inv_nonneg.mpr (add_nonneg hx.le ha)⟩
    let μ := ProbabilityTheory.gaussianReal 0 v
    let Z := ∫ y, D y ∂μ
    let G := (∫ y, y^2*D y ∂μ)/Z - ((∫ y, y*D y ∂μ)/Z)^2
    Integrable D μ → Integrable D₁ μ → Integrable D₂ μ →
    Integrable (fun y => y*D y) μ → Integrable (fun y => y*D₁ y) μ →
    Integrable (fun y => y^2*D y) μ → 0<Z →
    (∫ y,D₁ y ∂μ) = 0 → (∫ y, D₂ y ∂μ)/Z = ∫ r in Ioc 0 1, F r →
    (x+a)^(n+2) * |G-(x+a)⁻¹| ≤ ((2*n).factorial:ℝ)/2^(2*n) *
      ∫ r in Ioc 0 1, W r*r⁻¹^(2*n) := by
  intro v μ Z G h₀ h₁ h₂ hX hX₁ hXX hZ center trace
  have pos := add_pos_of_pos_of_nonneg hx ha
  have response := gaussian_weighted_response (v:=v) (show 0<v from inv_pos.mpr pos)
    D D₁ D₂ d₁ d₂ h₀ h₁ h₂ hX hX₁ hXX hZ
  change G-(x+a)⁻¹ = ((x+a)⁻¹)^2*((∫ y,D₂ y ∂μ)/Z-((∫ y,D₁ y ∂μ)/Z)^2) at response
  rw [center,trace,zero_div,zero_pow (by decide),sub_zero] at response
  rw [response,abs_mul,abs_of_nonneg (sq_nonneg _),pow_add]
  have cancel : (x+a)^2 * ((x+a)⁻¹)^2 = 1 := by rw [←mul_pow,mul_inv_cancel₀ pos.ne',one_pow]
  rw [mul_assoc,←mul_assoc ((x+a)^2),cancel,one_mul]
  exact (two_mark_depth_decay hx.le ha n W F hW hW₀ hWn meas mark).2

end UV.RevisionSpectrum
