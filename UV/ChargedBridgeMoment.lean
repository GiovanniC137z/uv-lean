import UV.ContinueWilsonMarkedReturnLaw
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Midpoint-to-duration transfer for the common normal return. The two
heat densities are multiplied before integrating the midpoint law. -/

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace UV.ChargedBridge

def upperGammaMass (a z : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi z, ENNReal.ofReal (t^(a-1)*exp (-t))

def shortClockMass (a r : ℝ) : ℝ≥0∞ :=
  ∫⁻ L in Ioo (0:ℝ) 1, ENNReal.ofReal (L^(-1-a)*exp (-(r^2/L)))

/-- Change of variables t=r²/L in the positive integral, including its
Jacobian and both ends of the interval. -/
theorem short_clock_gamma (a : ℝ) {r : ℝ} (hr : 0 < r) :
    shortClockMass a r = ENNReal.ofReal (r^(-2*a)) * upperGammaMass a (r^2) := by
  let z := r^2
  have hz : 0 < z := sq_pos_of_pos hr
  let f := fun t : ℝ => z/t
  have hd (t : ℝ) (ht : t ∈ Ioi z) :
      HasDerivWithinAt f (-(z/t^2)) (Ioi z) t := by
    have ht' := hz.trans ht
    convert ((hasDerivAt_const t z).div (hasDerivAt_id t) ht'.ne').hasDerivWithinAt using 1
    simp only [id_eq]; ring
  have inj : InjOn f (Ioi z) := by
    intro x hx y hy he
    change z/x = z/y at he
    field_simp [(hz.trans hx).ne',(hz.trans hy).ne'] at he
    nlinarith only [he,hz]
  have image : f '' Ioi z = Ioo 0 1 := by
    ext L
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨div_pos hz (hz.trans ht), (div_lt_one (hz.trans ht)).mpr ht⟩
    · intro hL
      refine ⟨z/L,(lt_div_iff₀ hL.1).mpr (by nlinarith [mul_pos hz (sub_pos.mpr hL.2)]),?_⟩
      dsimp [f]; field_simp
  let G := fun L : ℝ => ENNReal.ofReal (L^(-1-a)*exp (-(z/L)))
  change (∫⁻ L in Ioo (0:ℝ) 1, G L) = _
  rw [←image,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd inj,
    upperGammaMass, ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := hz.trans ht
  have divcancel : z/(z/t)=t := by field_simp
  have scale : r^(-2*a) = z^(-a) := by
    rw [show -2*a = (2:ℝ)*(-a) by ring,rpow_mul hr.le,rpow_two]
  dsimp only [f,G]
  rw [abs_neg,abs_of_pos (div_pos hz (sq_pos_of_pos ht')),divcancel,scale,
    ←ENNReal.ofReal_mul (by positivity), ←ENNReal.ofReal_mul (rpow_nonneg hz.le _)]
  congr 1
  rw [div_rpow hz.le ht'.le, rpow_sub hz, rpow_sub ht', rpow_neg_one, rpow_neg_one,
    rpow_neg hz.le, rpow_sub ht',rpow_one]
  field_simp [hr.ne',ht'.ne',hz.ne',(rpow_pos_of_pos hz a).ne',(rpow_pos_of_pos ht' a).ne']

theorem upperGammaMass_bounds {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    0 < upperGammaMass a 1 ∧ upperGammaMass a 1 ≤ upperGammaMass a (r^2) ∧
    upperGammaMass a (r^2) ≤ ENNReal.ofReal (Gamma a) := by
  let f := fun t : ℝ => t^(a-1)*exp (-t)
  have ht := GammaIntegral_convergent ha
  have hg : IntegrableOn f (Ioi 0) := by simpa only [f,mul_comm] using ht
  have hn (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : 0 < f x := mul_pos (rpow_pos_of_pos hx _) (exp_pos _)
  have full : upperGammaMass a 0 = ENNReal.ofReal (Gamma a) := by
    rw [upperGammaMass,←ofReal_integral_eq_lintegral_ofReal hg, Gamma_eq_integral ha]
    · congr 1; apply integral_congr_ae; filter_upwards with t; exact mul_comm _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htt using (hn t htt).le
  have mono : Antitone (upperGammaMass a) := fun _ _ h => lintegral_mono_set (Ioi_subset_Ioi h)
  refine ⟨?_,mono (by nlinarith [hr.1,hr.2,mul_nonneg hr.1.le (sub_nonneg.mpr hr.2)]),
    (mono (sq_nonneg r)).trans_eq full⟩
  have hone : 0 < ∫ x in Ioi (1:ℝ), f x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hg.mono_set (Ioi_subset_Ioi zero_le_one))).mpr
    · have he : Function.support f ∩ Ioi (1:ℝ) = Ioi 1 := by
        ext x; exact ⟨fun h => h.2,fun h => ⟨(hn x (zero_lt_one.trans (show (1:ℝ)<x from h))).ne',h⟩⟩
      rw [he]; simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hn t (zero_lt_one.trans (show (1:ℝ)<t from ht))).le
  unfold upperGammaMass
  rw [←ofReal_integral_eq_lintegral_ofReal (hg.mono_set (Ioi_subset_Ioi zero_le_one))]
  · exact ENNReal.ofReal_pos.mpr hone
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hn t (zero_lt_one.trans (show (1:ℝ)<t from ht))).le

end UV.ChargedBridge
