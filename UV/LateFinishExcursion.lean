import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact chord integrals and shape-raised gamma responses. -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory Real Filter Set

def chord (z t : ℝ) := 1+4*z*t*(1-t)

private theorem chord_pos {z : ℝ} (hz : 0≤z) (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
    0 < chord z t := by
  rw [uIcc_of_le zero_le_one] at ht
  have := ht.1
  have := sub_nonneg.mpr ht.2
  unfold chord
  positivity

theorem excursion_chords {z : ℝ} (hz : 0≤z) :
    (∫ t in (0:ℝ)..1,(chord z t)^(-(3/2:ℝ))) = (1+z)⁻¹ ∧
    (∫ t in (0:ℝ)..1,(chord z t)^(-(5/2:ℝ))) = (1+z/3)/(1+z)^2 := by
  let f := fun t => (2*t-1)/√(chord z t)
  have p (t : ℝ) (h : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f (2*(1+z)*(chord z t)^(-(3/2:ℝ))) t := by
    have e : HasDerivAt (chord z) (4*z*(1-2*t)) t := by
      have a := hasDerivAt_id' t
      convert (((a.const_mul (4*z)).mul (a.const_sub 1)).const_add 1) using 1
      ring
    have hq := chord_pos hz t h
    have he := (((hasDerivAt_id' t).const_mul 2).sub_const 1).div (e.sqrt hq.ne')
      (sqrt_pos_of_pos hq).ne'
    convert he using 1
    rw [Real.rpow_neg hq.le,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hq,Real.rpow_one,←Real.sqrt_eq_rpow,
      Real.sq_sqrt hq.le]
    field_simp
    rw [Real.sq_sqrt hq.le]
    unfold chord
    ring
  let g := fun t => f t + z*(f t)^3/3
  have q (t : ℝ) (h : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt g (2*(1+z)^2*(chord z t)^(-(5/2:ℝ))) t := by
    have a := p t h
    have hq := chord_pos hz t h
    convert a.add (((a.pow 3).const_mul z).div_const 3) using 1
    rw [show -(5/2:ℝ)= -(3/2:ℝ)+ -1 by norm_num,Real.rpow_add hq,Real.rpow_neg_one]
    norm_num [f,div_pow,Real.sq_sqrt hq.le]
    field_simp
    unfold chord
    ring
  have i (k b : ℝ) : IntervalIntegrable (fun t => b*(chord z t)^k) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t h
    have hq := chord_pos hz t h
    exact (continuousAt_const.mul (((show Continuous (chord z) by unfold chord;fun_prop).continuousAt
      ).rpow_const (Or.inl hq.ne'))).continuousWithinAt
  have ep : f 0= -1 := by simp [f,chord]
  have eq : f 1=1 := by norm_num [f,chord]
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt p (i _ _)
  have w := intervalIntegral.integral_eq_sub_of_hasDerivAt q (i _ _)
  rw [intervalIntegral.integral_const_mul,ep,eq] at v
  simp only [intervalIntegral.integral_const_mul,g,ep,eq] at w
  constructor
  · rw [←mul_right_inj' (by positivity : 2*(1+z) ≠ 0),v]
    field_simp
    ring
  · rw [←mul_right_inj' (by positivity : 2*(1+z)^2 ≠ 0),w]
    field_simp
    ring

/-- The raw gamma and chord integral with rate S/4 and Laplace insertion
X t(1−t). The exponent α includes the powers of T from the insertions. -/
def raised (α S X : ℝ) := ∫ t in (0:ℝ)..1, ∫ T in Ioi (0:ℝ),
    T^(α-1)*exp (-((S/4+X*t*(1-t))*T))

theorem raised_chord {α S X : ℝ} (ha : 0<α) (hs : 0<S) (hx : 0≤X) :
    raised α S X = (S/4)^(-α)*Gamma α*(∫ t in (0:ℝ)..1,(chord (X/S) t)^(-α)) := by
  unfold raised
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have hp := chord_pos (div_nonneg hx hs.le) _ ht
  have he : S/4+X*t*(1-t)= S/4*chord (X/S) t := by unfold chord;field_simp
  dsimp only
  rw [he,integral_rpow_mul_exp_neg_mul_Ioi ha (mul_pos (by positivity) hp),one_div,
    Real.inv_rpow (by positivity),←Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) hp.le]
  ring

private theorem raised_difference {α S X : ℝ} (ha : 0<α) (hs : 0<S) (hx : 0≤X) :
    raised α S 0-raised α S X = (S/4)^(-α)*Gamma α*
      (1-(∫ t in (0:ℝ)..1,(chord (X/S) t)^(-α))) := by
  rw [raised_chord ha hs hx,raised_chord ha hs le_rfl,mul_sub,mul_one]
  simp [chord]

/-- Integral evaluation after the given pinned variance and gamma density
have been reduced to the time and chord variables. -/
theorem excursion_response {s X : ℝ} (hs : 0<s) (hx : 0≤X) :
    2*√(s/4)/√π*(raised (3/2) s 0-raised (3/2) s X)=4/s*(X/(X+s)) := by
  rw [raised_difference (by norm_num) hs hx,(excursion_chords (div_nonneg hx hs.le)).1,
    show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq,
    Real.rpow_neg (by positivity),Real.rpow_add (by positivity),Real.rpow_one,←Real.sqrt_eq_rpow]
  field_simp
  ring

/-- Per-level magnetic response, before summing the Landau levels. -/
theorem magnetic_response {S X : ℝ} (hs : 0<S) (hx : 0<X) (μ b : ℝ) :
    4*b*√μ/√π*(raised (5/2) S 0-raised (5/2) S X)/X =
      3*b*√μ*(S/4)^(-(5/2:ℝ))*(1/(X+S)+2*S/(3*(X+S)^2)) := by
  have h : Gamma (5/2)=3/4*√π := by
    rw [show (5/2:ℝ)=1/2+1+1 by norm_num,Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
    ring
  rw [raised_difference (by norm_num) hs hx.le,(excursion_chords (div_nonneg hx.le hs.le)).2,h]
  field_simp
  ring

end UV.LateFinish
