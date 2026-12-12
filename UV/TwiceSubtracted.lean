import UV.GeneralQED
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The positive continuum for the transit of order five halves.
The primitive is evaluated with both subtractions in place. -/
noncomputable section
namespace UV.TwiceSubtracted
open MeasureTheory Filter Real Set
open scoped Topology

def g (u : ℝ) := (arctan u + u / (1+u^2))/2
def j (u : ℝ) := 3/4 * g u + u / (1+u^2)^2 / 4

theorem g_deriv (u : ℝ) : HasDerivAt g (1/(1+u^2)^2) u := by
  have hn : 0 < 1+u^2 := by positivity
  unfold g
  convert ((hasDerivAt_arctan u).add ((hasDerivAt_id' u).div
    (((hasDerivAt_id' u).pow 2).const_add 1) hn.ne')).div_const 2 using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem j_deriv (u : ℝ) : HasDerivAt j (1/(1+u^2)^3) u := by
  have hn : 0 < 1+u^2 := by positivity
  unfold j
  convert ((g_deriv u).const_mul (3/4)).add (((hasDerivAt_id' u).div
    ((((hasDerivAt_id' u).pow 2).const_add 1).pow 2) (by simp only [Pi.pow_apply]; positivity)).div_const 4) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

def primitive (q t : ℝ) :=
  (√(1+q))^5 * arctan (t/√(1+q)) - (3*q^2+3*q+1)*arctan t +
    (3*q^2+q)*g t - q^2*j t

def rational (q t : ℝ) := q^3*t^6 / ((1+t^2)^3 * (1+t^2+q))

theorem atan_deriv {q : ℝ} (hq : 0 < q) (t : ℝ) :
    HasDerivAt (fun t => (√(1+q))^5 * arctan (t/√(1+q))) ((1+q)^3/(1+t^2+q)) t := by
  have hh : 0 < √(1+q) := by positivity
  have hd : 0 < 1+t^2+q := by positivity
  convert (((hasDerivAt_arctan (t/√(1+q))).comp t
    ((hasDerivAt_id' t).div_const _)).const_mul ((√(1+q))^5)) using 1
  rw [div_pow,Real.sq_sqrt (by positivity),show (√(1+q))^5 = (1+q)^2*√(1+q) by
    rw [show 5=2*2+1 by decide,pow_succ,pow_mul,sq_sqrt (by positivity)]]
  field_simp
  ring

set_option maxHeartbeats 700000 in
theorem primitive_deriv {q : ℝ} (hq : 0 < q) (t : ℝ) :
    HasDerivAt (primitive q) (rational q t) t := by
  have hn : 0 < 1+t^2 := by positivity
  have hd : 0 < 1+t^2+q := by positivity
  unfold primitive rational
  convert (((atan_deriv hq t).sub ((hasDerivAt_arctan t).const_mul (3*q^2+3*q+1))).add
    ((g_deriv t).const_mul (3*q^2+q))).sub ((j_deriv t).const_mul (q^2)) using 1
  field_simp
  ring

theorem rational_integral {q : ℝ} (hq : 0 < q) :
    IntegrableOn (rational q) (Ioi 0) ∧
    (∫ t in Ioi 0, rational q t) =
      π/2 * ((√(1+q))^5 - 1 - 5*q/2 - 15*q^2/8) := by
  have hfrac : Tendsto (fun x : ℝ => x / (1 + x ^ 2)) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun x : ℝ => x⁻¹)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using by positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← one_div, div_le_div_iff₀ (by positivity) hx]
      nlinarith
    · exact tendsto_inv_atTop_zero
  have hfrac' : Tendsto (fun x : ℝ => x / (1+x^2)^2) atTop (𝓝 0) := by
    simp_rw [sq (1+_ : ℝ), ← div_div]
    exact hfrac.div_atTop (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide)))
  have h := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hg : Tendsto g atTop (𝓝 ((π/2+0)/2)) := (h.add hfrac).div_const 2
  have hj := (hg.const_mul (3/4)).add (hfrac'.div_const 4)
  have hi := (((h.comp (tendsto_id.atTop_div_const (by positivity : 0 < √(1+q)))).const_mul
      ((√(1+q))^5)).sub (h.const_mul (3*q^2+3*q+1)) |>.add
      (hg.const_mul (3*q^2+q))).sub (hj.const_mul (q^2))
  have d := fun (t : ℝ) (_ : t ∈ Ici (0:ℝ)) => primitive_deriv hq t
  have pos (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) : 0 ≤ rational q t := by unfold rational; positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' d pos hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d pos hi]
  simp [primitive,j,g]
  ring

def continuum (b X s : ℝ) := (s/b-1)^(5/2:ℝ) / (π*s^3*(X+s))

theorem positive {b X s : ℝ} (hb : 0 < b) (hx : 0 < X) (hs : b < s) :
    0 < continuum b X s := by
  have hn := sub_pos.mpr ((one_lt_div hb).mpr hs)
  have := hb.trans hs
  unfold continuum
  positivity

theorem five_halves {x : ℝ} (hx : 0 ≤ x) : x^(5/2:ℝ) = (√x)^5 := by
  rw [Real.rpow_div_two_eq_sqrt _ hx]
  norm_cast

theorem substitution {b X : ℝ} (hb : 0 < b) (hx : 0 < X) :
    IntegrableOn (continuum b X) (Ioi b) ∧
    (∫ s in Ioi b, continuum b X s) =
      2/(π*X^3) * ∫ t in Ioi 0, rational (X/b) t := by
  let f (t : ℝ) := b*(1+t^2)
  have im : f '' Ioi 0 = Ioi b := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      have h := mul_pos hb (sq_pos_of_pos (show 0 < t from ht))
      change b < b*(1+t^2)
      linarith
    · intro hs
      have h := sub_pos.mpr ((one_lt_div hb).mpr (show b < s from hs))
      refine ⟨√(s/b-1),sqrt_pos.mpr h,?_⟩
      unfold f
      rw [sq_sqrt h.le]
      field_simp
      ring
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt f (2*b*t) (Ioi 0) t := by
    intro t _
    apply HasDerivAt.hasDerivWithinAt
    convert ((((hasDerivAt_id' t).pow 2).const_add 1).const_mul b) using 1
    ring
  have inj : InjOn f (Ioi 0) := by
    intro t ht u hu h
    exact (sq_eq_sq₀ ht.le hu.le).mp (add_left_cancel (mul_left_cancel₀ hb.ne' h))
  have eq (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      |2*b*t| • continuum b X (f t) = 2/(π*X^3) * rational (X/b) t := by
    change 0 < t at ht
    unfold f continuum rational
    rw [smul_eq_mul,abs_of_pos (by positivity : 0 < 2*b*t),mul_div_cancel_left₀ _ hb.ne',
      add_sub_cancel_left, five_halves (sq_nonneg _),sqrt_sq ht.le]
    have h : 0 < 1+t^2+X/b := by positivity
    field_simp
    ring
  rw [← im,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd inj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd inj]
  constructor
  · have hi : IntegrableOn (fun t => 2/(π*X^3) * rational (X/b) t) (Ioi 0) :=
      (rational_integral (div_pos hx hb)).1.const_mul _
    apply hi.congr_fun _ measurableSet_Ioi
    exact fun t ht => (eq t ht).symm
  · rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi eq

theorem dispersion {b X : ℝ} (hb : 0 < b) (hx : 0 < X) :
    (1+X/b)^(5/2:ℝ)/X = X⁻¹ + 5/(2*b) + 15*X/(8*b^2) +
      X^2 * ∫ s in Ioi b, continuum b X s := by
  rw [(substitution hb hx).2,(rational_integral (div_pos hx hb)).2,
    five_halves (by positivity)]
  field_simp
  ring

def weight (b s : ℝ) := (s/b-1)^(5/2:ℝ)/(π*s)

theorem continuum_weight {b X s : ℝ} (hb : 0 < b) (hx : 0 < X) (hs : b < s) :
    continuum b X s = (X+s)⁻¹ * (weight b s / s^2) := by
  have := hb.trans hs
  unfold continuum weight
  field_simp

theorem first_moment_diverges {b : ℝ} (hb : 0 < b) :
    ¬ IntegrableOn (fun s => s*weight b s) (Ioi b) := by
  intro hi
  have ht := hi.mono_set (Ioi_subset_Ioi (show b ≤ 2*b by linarith))
  have hc : IntegrableOn (fun _ : ℝ => π⁻¹) (Ioi (2*b)) := by
    refine ht.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 2*b < s := hs
    have hp : 0 < s := by linarith
    have hr : 1 ≤ s/b-1 := by linarith [(lt_div_iff₀ hb).mpr hs']
    have hl := Real.one_le_rpow hr (by norm_num : (0:ℝ) ≤ 5/2)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ π⁻¹), weight]
    field_simp
    rwa [sub_div,div_self hb.ne']
  simp [integrableOn_const_iff,Real.volume_Ioi,Real.pi_ne_zero] at hc

theorem sewing {b X : ℝ} (hb : 0 < b) (hx : 0 < X) :
    X * (1+X/b)^(-(5/2:ℝ)) * ((1+X/b)^(5/2:ℝ)/X) = 1 := by
  rw [Real.rpow_neg (by positivity)]
  field_simp


end UV.TwiceSubtracted
