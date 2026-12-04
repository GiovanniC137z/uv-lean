import UV.VerifyVisitGamma
import UV.ExponentialTail
import UV.RadialErrorFunction
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Fourier and proper-time integrals for transported point visits on the normal line. -/
noncomputable section
open MeasureTheory Set Real
namespace UV.RootVisits

/-- A signed shift covers both charged roots. The phase retains the orientation
of the displacement and the Fourier integral uses the measure dξ/(2π). -/
theorem shifted_heat_kernel {t : ℝ} (ht : 0 < t) (v d : ℝ) :
    (∫ ξ : ℝ, Complex.exp (- (t : ℂ) * ((ξ : ℂ) + v)^2 + Complex.I * ξ * d)) /
        (2 * (π : ℂ)) =
      Complex.exp (-Complex.I * v * d) * (exp (-d^2 / (4*t)) : ℝ) /
        (sqrt (4*π*t) : ℝ) := by
  let c := -2*(t : ℂ)*v + Complex.I*d
  let b := -(t : ℂ)*v^2
  have hex (ξ : ℝ) : -(t : ℂ) * ((ξ : ℂ)+v)^2 + Complex.I * ξ * d =
      -(t : ℂ)*ξ^2 + c*ξ+b := by dsimp [b,c]; ring
  simp_rw [hex]
  rw [integral_cexp_quadratic (b := -(t : ℂ)) (by simpa using ht) c b, neg_neg]
  have he : b - c^2/(4 * -(t : ℂ)) = -Complex.I*v*d + ((-d^2/(4*t) : ℝ) : ℂ) := by
    dsimp [b,c]
    push_cast
    field_simp [ht.ne']
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  rw [he, Complex.exp_add, ← Complex.ofReal_exp]
  have hs : ((π : ℂ) / t) ^ (1/2 : ℂ) = (sqrt (π/t) : ℝ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [hs]
  have hden : sqrt (π/t) * sqrt (4*π*t) = 2*π := by
    rw [← sqrt_mul (by positivity), show π/t*(4*π*t) = (2*π)^2 by field_simp; ring,
      sqrt_sq (by positivity)]
  have hden' := congrArg Complex.ofReal hden
  push_cast at hden'
  have hv : (sqrt (4*π*t) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (by positivity : 0 < 4*π*t)).ne'
  apply (div_eq_div_iff (by exact_mod_cast (mul_pos (by norm_num : 0 < (2:ℝ)) pi_pos).ne') hv).mpr
  linear_combination Complex.exp (-Complex.I*v*d) * (exp (-d^2/(4*t)) : ℝ) * hden'

open private normal_time_inv_chart_image from UV.VerifyVisitGamma

/-- Change of variables u=A/t, allowing the half-integer shapes needed for
odd word lengths. Integrability is established before evaluating the integral. -/
theorem inverse_time_moment {a A T : ℝ} (ha : 0 < a) (hA : 0 < A) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => exp (-(A/t)) / (t^a*t)) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, exp (-(A/t)) / (t^a*t)) = upperIncompleteGamma a (A/T) / A^a := by
  let g (u : ℝ) := u^(a-1) * exp (-u) / A^a
  have hi : IntegrableOn g (Ici (A/T)) := by
    have base : IntegrableOn (fun u : ℝ => u^(a-1)*exp (-u)) (Ioi 0) := by
      simpa only [rpow_one, neg_one_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a-1) (b := 1)
          (by linarith) (by norm_num) (by norm_num))
    exact (base.mono_set (fun u hu => (div_pos hA hT).trans_le hu)).div_const _
  have derv (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      HasDerivWithinAt (fun s : ℝ => A/s) (-A/t^2) (Ioc 0 T) t := by
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_const t A).div (hasDerivAt_id t) ht.1.ne' using 1
    simp
  have inj : InjOn (fun t : ℝ => A/t) (Ioc 0 T) := by
    intro x hx y hy h
    exact (mul_left_cancel₀ hA.ne' ((div_eq_div_iff hx.1.ne' hy.1.ne').mp h)).symm
  have eqn (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      |-A/t^2| • g (A/t) = exp (-(A/t)) / (t^a*t) := by
    have hp := ht.1
    simp only [g, smul_eq_mul, abs_div, abs_neg, abs_of_pos hA, abs_of_nonneg (sq_nonneg t),
      div_rpow hA.le hp.le, rpow_sub hA a 1, rpow_sub hp a 1, rpow_one]
    field_simp [hA.ne', hp.ne', (rpow_pos_of_pos hA a).ne', (rpow_pos_of_pos hp a).ne']
  have img := normal_time_inv_chart_image hA hT
  have baseInt := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc derv inj g).mp
    (img ▸ hi)
  refine ⟨baseInt.congr_fun eqn measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc eqn,
    ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc derv inj g, img,
    integral_Ici_eq_integral_Ioi]
  exact integral_div _ _

/-- Integrated normalized heat factor of m point visits, for every positive
effective distance D and every choice of positive time fractions. -/
theorem point_visit_word_cost (m : ℕ) (hm : 0 < m) (fraction : Fin m → ℝ)
    (hfrac : ∀ j, 0 < fraction j) {D T : ℝ} (hD : 0 < D) (hT : 0 < T) :
    let a := (m : ℝ)/2
    let P := sqrt (∏ j, fraction j)
    0 < P ∧ IntegrableOn (fun t : ℝ => exp (-D^2/(4*t)) / ((4*π*t)^a * P * t)) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, exp (-D^2/(4*t)) / ((4*π*t)^a * P * t)) =
        upperIncompleteGamma a (D^2/(4*T)) / (π^a * D^m * P) := by
  intro a P
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < D^2/4 := by positivity
  obtain ⟨hi, he⟩ := inverse_time_moment ha hA hT
  have same (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T) :
      (exp (-(D^2/4/t)) / (t^a*t)) / ((4*π)^a * P) =
        exp (-D^2/(4*t)) / ((4*π*t)^a * P * t) := by
    rw [mul_rpow (show 0 ≤ 4*π by positivity) ht.1.le]
    rw [show -(D^2/4/t) = -D^2/(4*t) by ring]
    ring
  have hP : 0 < P := sqrt_pos.mpr (Finset.prod_pos fun i _ => hfrac i)
  refine ⟨hP, IntegrableOn.congr_fun (hi.div_const _) same measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc same, integral_div, he,
    show D^2/4/T = D^2/(4*T) by ring]
  have hp : (D^2/4)^a * (4*π)^a = π^a * D^m := by
    rw [← mul_rpow hA.le (by positivity), show D^2/4*(4*π) = π*D^2 by ring,
      mul_rpow pi_pos.le (sq_nonneg D), ← rpow_natCast D 2, ← rpow_mul hD.le]
    dsimp [a]
    rw [show (2 : ℝ) * ((m : ℝ)/2) = m by ring, rpow_natCast]
  rw [div_div, ← mul_assoc, hp]

/-- Multiplication of the actual Fourier integrals along a closed word
removes the flat phase. The weighted displacement is computed from all legs. -/
theorem closed_word_heat_product (m : ℕ) (fraction displacement : Fin m → ℝ)
    (hf : ∀ j, 0 < fraction j) (closed : ∑ j, displacement j = 0)
    (v : ℝ) {t : ℝ} (ht : 0 < t) :
    (∏ j, (∫ ξ : ℝ, Complex.exp (-((fraction j * t : ℝ) : ℂ) * ((ξ : ℂ)+v)^2 +
      Complex.I * ξ * displacement j)) / (2*(π : ℂ))) =
    ((exp (-(∑ j, displacement j ^ 2 / fraction j) / (4*t)) /
        ((4*π*t)^((m:ℝ)/2) * sqrt (∏ j, fraction j)) : ℝ) : ℂ) := by
  have phases : (∏ j, Complex.exp (-Complex.I * v * displacement j)) = 1 := by
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, closed]
    simp
  have heat : (∏ j, exp (-displacement j^2/(4*(fraction j*t)))) =
      exp (-(∑ j, displacement j^2/fraction j)/(4*t)) := by
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have roots : (∏ j, sqrt (4*π*(fraction j*t))) =
      (4*π*t)^((m:ℝ)/2) * sqrt (∏ j, fraction j) := by
    have leg (j : Fin m) : sqrt (4*π*(fraction j*t)) = sqrt (4*π*t)*sqrt (fraction j) := by
      rw [← sqrt_mul (by positivity), show 4*π*t*fraction j = 4*π*(fraction j*t) by ring]
    simp_rw [leg]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [sqrt_eq_rpow]
    rw [Real.finset_prod_rpow _ _ (fun j _ => (hf j).le)]
    rw [← rpow_natCast _ m, ← rpow_mul (by positivity), show (1/2 : ℝ)*m = (m:ℝ)/2 by ring]
  simp_rw [shifted_heat_kernel (mul_pos (hf _) ht)]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, phases, one_mul,
    ← Complex.ofReal_prod, ← Complex.ofReal_prod, heat, roots, Complex.ofReal_div]

/-- The time integral of the entire closed scalar word, with its original
Fourier normalizations, has the Gamma cost in the manuscript. -/
theorem closed_word_proper_time (m : ℕ) (hm : 0 < m) (fraction displacement : Fin m → ℝ)
    (hf : ∀ j, 0 < fraction j) (closed : ∑ j, displacement j = 0)
    (v : ℝ) {D T : ℝ} (hD : 0 < D) (hT : 0 < T)
    (distance : D^2 = ∑ j, displacement j^2/fraction j) :
    (∫ t in Ioc 0 T, (∏ j, (∫ ξ : ℝ, Complex.exp
      (-((fraction j*t : ℝ) : ℂ)*((ξ:ℂ)+v)^2 + Complex.I*ξ*displacement j)) /
      (2*(π:ℂ))) / (t:ℂ)) =
      ((upperIncompleteGamma ((m:ℝ)/2) (D^2/(4*T)) /
        (π^((m:ℝ)/2) * D^m * sqrt (∏ j, fraction j)) : ℝ) : ℂ) := by
  have cost := (point_visit_word_cost m hm fraction hf hD hT).2.2
  rw [← cost, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [closed_word_heat_product m fraction displacement hf closed v ht.1, ← distance]
  push_cast
  ring

/-- The half-shape Gamma tail is the complementary Gaussian tail. -/
private theorem half_gamma_tail {b : ℝ} (hb : 0 < b) :
    upperIncompleteGamma (1/2) (b^2) = sqrt π * complementaryErrorFunction b := by
  let g (u : ℝ) := u ^ ((1/2:ℝ)-1) * exp (-u)
  have img : (fun y : ℝ => y^2) '' Ioi b = Ioi (b^2) := by
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact pow_lt_pow_left₀ hy hb.le (by decide)
    · intro hu
      have hpos : 0 < u := (sq_pos_of_pos hb).trans hu
      exact ⟨sqrt u, by
        have h := sqrt_lt_sqrt (sq_nonneg b) hu
        simpa only [sqrt_sq hb.le] using h, sq_sqrt hpos.le⟩
  have inj : InjOn (fun y : ℝ => y^2) (Ioi b) := by
    intro y hy z hz eqn
    simpa only [sqrt_sq (hb.trans hy).le, sqrt_sq (hb.trans hz).le] using congrArg sqrt eqn
  have der (y : ℝ) (_ : y ∈ Ioi b) :
      HasDerivWithinAt (fun x : ℝ => x^2) (2*y) (Ioi b) y := by
    apply HasDerivAt.hasDerivWithinAt
    simpa using (hasDerivAt_pow 2 y)
  have same (y : ℝ) (hy : y ∈ Ioi b) : |2*y| • g (y^2) = 2*exp (-y^2) := by
    have h := hb.trans hy
    simp only [g, abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) h), smul_eq_mul,
      show (1/2:ℝ)-1 = -(1/2) by norm_num, rpow_neg (sq_nonneg y),
      ← sqrt_eq_rpow, sqrt_sq h.le]
    field_simp
  change (∫ u in Ioi (b^2), g u) = _
  rw [← img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj,
    setIntegral_congr_fun measurableSet_Ioi same, integral_const_mul, complementaryErrorFunction]
  field_simp [(sqrt_pos.mpr pi_pos).ne']

/-- The nonzero displacement supplies exactly the displayed erfc cutoff, for
either orientation. The original integral with measure dt/t is absolute. -/
theorem single_displacement_cost {d T : ℝ} (hd : d ≠ 0) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => exp (-d^2/(4*t)) / sqrt (4*π*t) / t) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, exp (-d^2/(4*t)) / sqrt (4*π*t) / t) =
      complementaryErrorFunction (|d|/(2*sqrt T)) / |d| := by
  have h := point_visit_word_cost 1 (by decide) (fun _ => 1) (by simp)
    (abs_pos.mpr hd) hT
  replace h := h.2
  simp only [Nat.cast_one, sq_abs, Finset.prod_const_one, sqrt_one, mul_one,
    ← sqrt_eq_rpow, pow_one] at h
  let b := |d|/(2*sqrt T)
  have hb : 0 < b := div_pos (abs_pos.mpr hd) (by positivity)
  have harg : d^2/(4*T) = b^2 := by
    dsimp [b]
    rw [div_pow, mul_pow, sq_sqrt hT.le, sq_abs]
    norm_num
  rw [harg, half_gamma_tail hb] at h
  simp_rw [div_div] at *
  refine ⟨h.1, h.2.trans ?_⟩
  dsimp [b]
  field_simp [(sqrt_pos.mpr pi_pos).ne', hd]

end UV.RootVisits
