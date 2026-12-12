import UV.MeasuredFinishCharged
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real Filter

theorem endpoint_weight :
    IntegrableOn (fun x => betaParameter x ^ (-(3/4):ℝ)) (Ioo 0 1) := by
  have hi := Complex.betaIntegral_convergent (u:=1/4) (v:=1/4) (by norm_num) (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
  apply (IntegrableOn.mono_set hi.norm Ioo_subset_Ioc_self).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx' := sub_pos.mpr hx.2
  dsimp only [betaParameter]
  rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos hx.1,Complex.norm_cpow_eq_rpow_re_of_pos hx',
    Real.mul_rpow hx.1.le hx'.le]
  norm_num

theorem heat_fraction {a t : ℝ} (ha : 0<a) (ht : 0<t) {p : ℕ} (hp : 2≤p) :
    heatWeight a p t ≤ (t/a)^((7:ℝ)/4) := by
  by_cases h : t/a ≤ 1
  · apply (min_le_left _ _).trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) h (by
      have : (2:ℝ) ≤ p := by exact_mod_cast hp
      linarith)
  exact (min_le_right _ _).trans (Real.one_le_rpow (le_of_not_ge h) (by norm_num))

def heatSlice (s a : ℝ) (p : ℕ) (X b t : ℝ) :=
  b * (heatWeight a p t * exp (-(t*(s+b*X)))/t)

theorem slice_estimate {s a X b : ℝ} (hs : 0<s) (ha : 0<a) (hX : 0<X)
    (hb : 0<b) {p : ℕ} (hp : 2≤p) :
    0 < (∫ t in Ioi (0:ℝ), heatSlice s a p X b t) ∧
    (∫ t in Ioi (0:ℝ), heatSlice s a p X b t) ≤
      (Gamma (7/4)/a^(7/4:ℝ))*X^(-(7/4):ℝ)*b^(-(3/4):ℝ) := by
  let g := fun t : ℝ => b/a^(7/4:ℝ) * (t^((7:ℝ)/4-1) * exp (-(b*X*t)))
  have hi : IntegrableOn g (Ioi 0) := by
    simpa only [g,rpow_one,neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(7:ℝ)/4-1) (p:=1) (by norm_num)
        le_rfl (mul_pos hb hX)).const_mul (b/a^(7/4:ℝ))
  have pos (t : ℝ) (ht : 0<t) : 0 < heatSlice s a p X b t := by
    unfold heatSlice heatWeight
    positivity
  have le (t : ℝ) (ht : 0<t) : heatSlice s a p X b t ≤ g t := by
    have hw := heat_fraction ha ht hp
    have he : exp (-(t*(s+b*X))) ≤ exp (-(b*X*t)) := exp_le_exp.mpr (by nlinarith)
    calc
      _ ≤ b * ((t/a)^(7/4:ℝ)*exp (-(b*X*t))/t) := by
        unfold heatSlice heatWeight
        unfold heatWeight at hw
        gcongr
      _ = g t := by
        unfold g
        rw [Real.div_rpow ht.le ha.le,Real.rpow_sub ht,Real.rpow_one]
        ring
  have hI : IntegrableOn (heatSlice s a p X b) (Ioi 0) := by
    apply hi.mono' (by unfold heatSlice heatWeight; exact (by fun_prop : Measurable _).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_of_nonneg (pos t ht).le]
    exact le t ht
  constructor
  · apply (integral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (pos t ht).le) hI).mpr
    rw [Measure.restrict_apply' measurableSet_Ioi]
    exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi)) (measure_mono fun t ht => ⟨(pos t ht).ne',ht⟩)
  refine (setIntegral_mono_on hI hi measurableSet_Ioi le).trans_eq ?_
  unfold g
  rw [integral_const_mul,integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (mul_pos hb hX),
    one_div,inv_rpow (by positivity),mul_rpow hb.le hX.le,rpow_neg hb.le,rpow_neg hX.le,
    show (7:ℝ)/4=3/4+1 by norm_num,rpow_add_one hb.ne',rpow_add_one hX.ne']
  field_simp

open private measuredTerm from UV.MeasuredFinishCharged

/-- A nonzero charge is necessary for strict positivity. -/
theorem polarization_bound {s e a X : ℝ} {p : ℕ} (hs : 0<s) (he : e ≠ 0)
    (ha : 0<a) (hX : 0<X) (hp : 2≤p) :
    0 < recordResponse s e a p X ∧ recordResponse s e a p X ≤
      (e^2/(2*π^2)*(Gamma (7/4)/a^(7/4:ℝ))) * X^(-(7/4):ℝ) *
        ∫ x in Ioo (0:ℝ) 1, betaParameter x ^ (-(3/4):ℝ) := by
  let f := fun x => ∫ t in Ioi (0:ℝ), heatSlice s a p X (betaParameter x) t
  let C := Gamma (7/4)/a^(7/4:ℝ)*X^(-(7/4):ℝ)
  have hi : IntegrableOn f (Ioo 0 1) := by
    have q := (measured_int ha (p:=p) (by omega) hs hX.le).integral_prod_left
    exact IntegrableOn.mono_set q Ioo_subset_Ioc_self
  have eq : recordResponse s e a p X = e^2/(2*π^2) * ∫ x in Ioo (0:ℝ) 1, f x := by
    unfold recordResponse f heatSlice
    rw [integral_Ioc_eq_integral_Ioo]
    simp_rw [integral_const_mul]
  have b (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < betaParameter x :=
    mul_pos hx.1 (sub_pos.mpr hx.2)
  have pos (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < f x :=
    (slice_estimate hs ha hX (b x hx) hp).1
  rw [eq]
  constructor
  · apply mul_pos (by positivity)
    apply (integral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => (pos x hx).le) hi).mpr
    rw [Measure.restrict_apply' measurableSet_Ioo]
    exact lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (zero_lt_one : (0:ℝ)<1)))
      (measure_mono fun x hx => ⟨(pos x hx).ne',hx⟩)
  · rw [mul_assoc (e^2 / _),mul_assoc (e^2 / _),←integral_const_mul C]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hi (endpoint_weight.const_mul C) measurableSet_Ioo
        (fun x hx => (slice_estimate hs ha hX (b x hx) hp).2)) (by positivity)

end UV.MeasuredFinish
