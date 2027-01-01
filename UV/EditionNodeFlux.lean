import UV.RadialAveraging
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Gaussian flux at one shared shell radius. The averaging is performed
after taking the characteristic function of the smeared component. -/
noncomputable section
namespace UV.CurvatureSmear
open MeasureTheory Real Set ProbabilityTheory

theorem flux_change (g : ℝ) :
    (∫ r in Ioo (0:ℝ) 1, 248*r^247 * exp (-g*(r^4)⁻¹)) =
      62*∫ t in Ioi (1:ℝ), (t^63)⁻¹ * exp (-g*t) := by
  let J := Ioo (0:ℝ) 1
  let f := fun r : ℝ => (r^4)⁻¹
  have hi : InjOn f J := by
    intro x hx y hy e
    exact (pow_left_inj₀ hx.1.le hy.1.le (by decide : (4:ℕ)≠0)).mp (inv_injective e)
  have im : f '' J = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact one_lt_inv₀ (pow_pos hr.1 4) |>.mpr (pow_lt_one₀ hr.1.le hr.2 (by decide))
    · intro ht
      have ht' : 1<t := ht
      have ht0 : 0<t := by linarith
      have ht1 := (inv_lt_one₀ ht0).mpr ht'
      have hs {x : ℝ} (hx : x<1) : √x<1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hx)
      refine ⟨√(√t⁻¹),⟨by positivity,hs (hs ht1)⟩,?_⟩
      unfold f
      rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity),inv_inv]
  have hd (r : ℝ) (hr : r∈J) : HasDerivWithinAt f (-(4/r^5)) J r := by
    have hp : 0<r := hr.1
    have h := (((hasDerivAt_id' r).pow 4).inv (by dsimp; positivity)).hasDerivWithinAt (s:=J)
    convert h using 1
    norm_num
    field_simp
  rw [←im,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hp : 0<r := hr.1
  simp only [smul_eq_mul,abs_neg,abs_of_pos (show 0<4/r^5 by positivity),f,inv_pow,inv_inv,
    ←pow_mul]
  field_simp
  ring

theorem gaussian_flux {L A r : ℝ} (hL : 0<L) (hA : 0≤A) (hr : 0<r) (e : ℝ) :
    charFun (gaussianReal 0 (A/(2*(L*r)^4)).toNNReal) (e*L^2) =
      (exp (-(e^2*A/4)*(r^4)⁻¹):ℂ) := by
    rw [charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    have hL0 : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
    have hr0 : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
    field_simp
    ring

theorem tail_integrable {g : ℝ} (hg : 0≤g) :
    IntegrableOn (fun t : ℝ => (t^63)⁻¹ * exp (-g*t)) (Ioi 1) := by
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-63:ℝ)< -1) zero_lt_one).mono'
    (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0<t := zero_lt_one.trans ht
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg hp.le]
  rw [show (63:ℝ)=((63:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) hp.le))

theorem radial_flux {L A : ℝ} (hL : 0<L) (hA : 0≤A) (e : ℝ) :
    (∫ r in Ioo (0:ℝ) 1, ((248*r^247:ℝ):ℂ) *
      charFun (gaussianReal 0 (A/(2*(L*r)^4)).toNNReal) (e*L^2)) =
    ((62*∫ t in Ioi (1:ℝ), (t^63)⁻¹ * exp (-(e^2*A/4)*t):ℝ):ℂ) := by
  rw [←flux_change,←integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [gaussian_flux hL hA hr.1,←Complex.ofReal_mul]

/-- The two coordinates of a Maxwell curl component supply exactly half of
the total radial Fourier norm in four dimensions. -/
theorem angular {g : ℝ → ℝ} (hg : Measurable g)
    (hw : Integrable (fun q : ScalarMomentum => g (‖q‖ ^ 2))) (i j : Fin 4) :
    (∫ q : ScalarMomentum, ((q i)^2+(q j)^2)*(g (‖q‖^2)/‖q‖^2)) =
    (∫ q : ScalarMomentum, g (‖q‖^2)) / 2 := by
  let G := fun t => g t / t
  have hG : Measurable G := hg.div measurable_id
  have he : (fun q : ScalarMomentum => ‖q‖^2 * G (‖q‖^2)) =ᵐ[volume]
      (fun q => g (‖q‖^2)) := by
    filter_upwards [(show ∀ᵐ q : ScalarMomentum, q≠0 from compl_mem_ae_iff.mpr (measure_singleton _))] with q hq
    exact mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq))
  have hI := hw.congr he.symm
  simp only [add_mul]
  simp only [show ∀ q : ScalarMomentum, (q i)^2=q i*q i from fun _ => pow_two _,show ∀ q : ScalarMomentum, (q j)^2=q j*q j from fun _ => pow_two _]
  change (∫ q : ScalarMomentum, q i*q i*G (‖q‖^2) + q j*q j*G (‖q‖^2)) = _
  rw [integral_add (radial_coordinate_product_integrable hG hI i i)
    (radial_coordinate_product_integrable hG hI j j),radial_coordinate_diagonal_integral hG hI,
    radial_coordinate_diagonal_integral hG hI,integral_congr_ae he]
  ring


theorem variance {u : ℝ} (hu : 0<u) {g : ℝ → ℝ} (hg : Measurable g)
    (hw : Integrable (fun q : ScalarMomentum => g (‖q‖ ^ 2))) (i j : Fin 4) :
    (∫ q : ScalarMomentum, ((q i)^2+(q j)^2)*(g (‖u • q‖^2)/‖q‖^2)) =
    (∫ q : ScalarMomentum, g (‖q‖^2)) / (2*u^4) := by
  let G := fun t => g (u^2*t)
  have he (q : ScalarMomentum) : g (‖u • q‖^2)=G (‖q‖^2) := by
    rw [norm_smul,Real.norm_of_nonneg hu.le,mul_pow]
  have hm : Measurable G := hg.comp (measurable_const.mul measurable_id)
  have hi := (integrable_comp_smul_iff volume _ hu.ne').mpr hw
  have hs := Measure.integral_comp_smul_of_nonneg volume (fun q : ScalarMomentum => g (‖q‖^2)) u
    (hR:=hu.le)
  simp only [he] at hi hs
  simp_rw [he]
  rw [angular hm hi,hs]
  simp only [ScalarMomentum,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul]
  ring

end UV.CurvatureSmear
