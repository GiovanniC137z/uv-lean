import UV.GaussianZeroEvaluation
import UV.RadialEndpointExpansion

/-! Exact rational enclosure machinery for the actual Stieltjes integral
exp(2) E1(2). Integer polynomial identities are checked by Lean; positivity
and the exponential moments turn them into certified integral bounds. -/

noncomputable section
open MeasureTheory Set Filter

namespace UV

def integerPolynomialEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * integerPolynomialEval cs x

def integerPolynomialMoment : ℕ → List ℤ → ℤ
  | _, [] => 0
  | n, c :: cs => c * (n.factorial : ℤ) + integerPolynomialMoment (n + 1) cs

def integerPolynomialAdd : List ℤ → List ℤ → List ℤ
  | [], ds => ds
  | cs, [] => cs
  | c :: cs, d :: ds => (c + d) :: integerPolynomialAdd cs ds

def integerPolynomialMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: cs, ds => integerPolynomialAdd (ds.map (fun d => c * d))
      (0 :: integerPolynomialMul cs ds)

def integerPolynomialDivideTwo : List ℤ → List ℤ × ℤ
  | [] => ([], 0)
  | c :: cs =>
      let p := integerPolynomialDivideTwo cs
      (p.2 :: p.1, c - 2 * p.2)

theorem integerPolynomialEval_continuous (cs : List ℤ) :
    Continuous (integerPolynomialEval cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

theorem integerPolynomialEval_map (c : ℤ) (cs : List ℤ) (x : ℝ) :
    integerPolynomialEval (cs.map (fun d => c * d)) x =
      (c : ℝ) * integerPolynomialEval cs x := by
  induction cs with
  | nil => simp [integerPolynomialEval]
  | cons d ds ih =>
      simp only [List.map_cons, integerPolynomialEval, Int.cast_mul, ih]
      ring

theorem integerPolynomialEval_add (cs ds : List ℤ) (x : ℝ) :
    integerPolynomialEval (integerPolynomialAdd cs ds) x =
      integerPolynomialEval cs x + integerPolynomialEval ds x := by
  induction cs generalizing ds with
  | nil => simp [integerPolynomialAdd, integerPolynomialEval]
  | cons c cs ih =>
      cases ds with
      | nil => simp [integerPolynomialAdd, integerPolynomialEval]
      | cons d ds =>
          simp only [integerPolynomialAdd, integerPolynomialEval, Int.cast_add, ih]
          ring

theorem integerPolynomialEval_mul (cs ds : List ℤ) (x : ℝ) :
    integerPolynomialEval (integerPolynomialMul cs ds) x =
      integerPolynomialEval cs x * integerPolynomialEval ds x := by
  induction cs with
  | nil => simp [integerPolynomialMul, integerPolynomialEval]
  | cons c cs ih =>
      simp only [integerPolynomialMul, integerPolynomialEval_add, integerPolynomialEval_map,
        integerPolynomialEval, Int.cast_zero, zero_add, ih]
      ring

theorem integerPolynomialEval_divideTwo (cs : List ℤ) (x : ℝ) :
    integerPolynomialEval cs x = (x + 2) *
      integerPolynomialEval (integerPolynomialDivideTwo cs).1 x +
        ((integerPolynomialDivideTwo cs).2 : ℝ) := by
  induction cs with
  | nil => simp [integerPolynomialEval, integerPolynomialDivideTwo]
  | cons c cs ih =>
      simp only [integerPolynomialEval, integerPolynomialDivideTwo, Int.cast_sub,
        Int.cast_mul, Int.cast_ofNat]
      rw [ih]
      ring

theorem integerPolynomial_exponential_integrable (cs : List ℤ) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ n * integerPolynomialEval cs x * Real.exp (-x)) (Ioi 0) := by
  induction cs generalizing n with
  | nil => simp [integerPolynomialEval]
  | cons c cs ih =>
      have hbase : IntegrableOn (fun x : ℝ => (c : ℝ) * (x ^ n * Real.exp (-x))) (Ioi 0) := by
        simpa only [one_mul] using
          (radial_exponential_nat_moment_integrable (by norm_num : (0 : ℝ) < 1) n).const_mul (c : ℝ)
      apply (hbase.add (ih (n + 1))).congr
      exact Eventually.of_forall (fun x => by
        dsimp [integerPolynomialEval]
        rw [pow_succ]
        ring)

theorem integerPolynomial_exponential_moment (cs : List ℤ) (n : ℕ) :
    (∫ x : ℝ in Ioi 0, x ^ n * integerPolynomialEval cs x * Real.exp (-x)) =
      (integerPolynomialMoment n cs : ℝ) := by
  induction cs generalizing n with
  | nil => simp [integerPolynomialEval, integerPolynomialMoment]
  | cons c cs ih =>
      have hbase : IntegrableOn (fun x : ℝ => (c : ℝ) * (x ^ n * Real.exp (-x))) (Ioi 0) := by
        simpa only [one_mul] using
          (radial_exponential_nat_moment_integrable (by norm_num : (0 : ℝ) < 1) n).const_mul (c : ℝ)
      have he : (fun x : ℝ => x ^ n * integerPolynomialEval (c :: cs) x * Real.exp (-x)) =
          (fun x => (c : ℝ) * (x ^ n * Real.exp (-x)) +
            x ^ (n + 1) * integerPolynomialEval cs x * Real.exp (-x)) := by
        funext x
        dsimp [integerPolynomialEval]
        rw [pow_succ]
        ring
      rw [he, integral_add hbase (integerPolynomial_exponential_integrable cs (n + 1)),
        integral_const_mul, ih]
      have hm := radial_exponential_nat_moment (by norm_num : (0 : ℝ) < 1) n
      simp only [one_mul, one_pow, div_one] at hm
      rw [hm]
      simp only [integerPolynomialMoment, Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem polynomialStieltjes_two_bounds (cs : List ℤ)
    (hb : 0 < (integerPolynomialDivideTwo (integerPolynomialMul cs cs)).2) :
    let p := integerPolynomialDivideTwo (integerPolynomialMul cs cs);
    -(integerPolynomialMoment 0 p.1 : ℝ) / (p.2 : ℝ) ≤
        Real.exp 2 * exponentialIntegral 2 ∧
      Real.exp 2 * exponentialIntegral 2 ≤
        ((integerPolynomialMoment 0 (integerPolynomialMul cs cs) : ℝ) / 2 -
          (integerPolynomialMoment 0 p.1 : ℝ)) / (p.2 : ℝ) := by
  let ss := integerPolynomialMul cs cs
  let p := integerPolynomialDivideTwo ss
  have hp : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hb
  have hs (x : ℝ) : integerPolynomialEval ss x = (integerPolynomialEval cs x) ^ 2 := by
    dsimp [ss]
    rw [integerPolynomialEval_mul]
    ring
  have hi : IntegrableOn (fun x : ℝ => integerPolynomialEval ss x * Real.exp (-x)) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integerPolynomial_exponential_integrable ss 0
  have hq : IntegrableOn (fun x : ℝ => integerPolynomialEval p.1 x * Real.exp (-x)) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using integerPolynomial_exponential_integrable p.1 0
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x) / (x + 2)) (Ioi 0) := by
    simpa using exponential_shifted_denominator_integrable
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) 1
  let f := fun x : ℝ => integerPolynomialEval ss x * Real.exp (-x) / (x + 2)
  have hf : IntegrableOn f (Ioi 0) := by
    apply (hi.div_const 2).mono'
    · exact (((integerPolynomialEval_continuous ss).measurable.mul (by fun_prop)).div
        (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      dsimp [f]
      rw [hs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hlow : 0 ≤ ∫ x : ℝ in Ioi 0, f x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    dsimp [f]
    rw [hs]
    positivity
  have hhigh : (∫ x : ℝ in Ioi 0, f x) ≤
      (integerPolynomialMoment 0 ss : ℝ) / 2 := by
    have hh := integral_mono_ae hf (hi.div_const 2) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      dsimp [f]
      rw [hs]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    rw [integral_div] at hh
    have hm := integerPolynomial_exponential_moment ss 0
    simp only [pow_zero, one_mul] at hm
    rwa [hm] at hh
  have he : (∫ x : ℝ in Ioi 0, f x) =
      (integerPolynomialMoment 0 p.1 : ℝ) +
        (p.2 : ℝ) * (Real.exp 2 * exponentialIntegral 2) := by
    have he' : ∀ x ∈ Ioi (0 : ℝ), f x =
        integerPolynomialEval p.1 x * Real.exp (-x) +
          (p.2 : ℝ) * (Real.exp (-x) / (x + 2)) := by
      intro x hx
      have hx' : x + 2 ≠ 0 := (by linarith [show 0 < x from hx] : 0 < x + 2).ne'
      dsimp [f]
      rw [integerPolynomialEval_divideTwo]
      change ((x + 2) * integerPolynomialEval p.1 x + (p.2 : ℝ)) * Real.exp (-x) / (x + 2) = _
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi he', integral_add hq (hbase.const_mul (p.2 : ℝ)),
      integral_const_mul]
    have hm := integerPolynomial_exponential_moment p.1 0
    simp only [pow_zero, one_mul] at hm
    rw [hm]
    have hi2 := exponential_shifted_first_integral (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 2)
    norm_num only [neg_mul, one_mul] at hi2
    rw [hi2]
  rw [he] at hlow hhigh
  dsimp only
  constructor
  · exact (div_le_iff₀ hp).mpr (by linarith)
  · exact (le_div_iff₀ hp).mpr (by linarith)

end UV
