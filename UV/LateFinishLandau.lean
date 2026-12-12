import UV.LateFinishExcursion
import Mathlib.Analysis.PSeries

/-! Infinite magnetic level sums following heat-duration reduction. -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory Real Set

def level (μ b : ℝ) (n : ℕ) := μ+(2*(n:ℝ)+1)*b

private theorem level_lower {μ b : ℝ} (hm : 0<μ) (hb : 0<b) (n : ℕ) :
    b*((n:ℝ)+1) ≤ level μ b n := by
  unfold level
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

private theorem level_pos {μ b : ℝ} (hm : 0<μ) (hb : 0<b) (n : ℕ) : 0<level μ b n :=
  lt_of_lt_of_le (by positivity) (level_lower hm hb n)

private theorem level_sum {b : ℝ} (hb : 0<b) (k : ℝ) (h : k < -1) :
    Summable (fun n : ℕ => (b*((n:ℝ)+1))^k) := by
  have v := ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr h)).mul_left (b^k)
  have e (n : ℕ) := Real.mul_rpow (z:=k) hb.le (by positivity : 0 ≤ (n:ℝ)+1)
  simpa [e] using v

def parallelPole (X A : ℝ) :=
  A^(-(5/2:ℝ))*(1/(X+4*A)+2*(4*A)/(3*(X+4*A)^2))

theorem parallel_series {μ b X : ℝ} (hm : 0<μ) (hb : 0<b) (hx : 0<X) :
    HasSum (fun n => 4*b*√μ/√π*
      (raised (5/2) (4*level μ b n) 0-raised (5/2) (4*level μ b n) X)/X)
        (3*b*√μ * ∑' n,parallelPole X (level μ b n)) := by
  have ss : Summable (fun n => parallelPole X (level μ b n)) := by
    apply Summable.of_nonneg_of_le _ _ ((level_sum hb (-(5/2)) (by norm_num)).mul_right (2/X))
    · intro n
      have := level_pos hm hb n
      unfold parallelPole
      positivity
    intro n
    have a := level_pos hm hb n
    unfold parallelPole
    refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) (level_lower hm hb n)
      (by norm_num)) ?_ (by positivity) (by positivity)
    have e : 2*(4*level μ b n)/(3*(X+4*level μ b n)^2) ≤ 1/(X+4*level μ b n) := by
      field_simp
      linarith
    have u : 1/(X+4*level μ b n) ≤ 1/X :=
      one_div_le_one_div_of_le hx (by linarith)
    rw [show 2/X=1/X+1/X by ring]
    exact add_le_add u (e.trans u)
  apply (ss.hasSum.mul_left (3*b*√μ)).congr_fun
  intro n
  have := level_pos hm hb n
  rw [magnetic_response (by positivity) hx,show 4*level μ b n/4=level μ b n by ring]
  unfold parallelPole
  ring

def transverseRate (μ b X : ℝ) (n : ℕ) (u : ℝ) :=
  (1-u)*level μ b n + u*level μ b (n+1)+u*(1-u)*X

def transverseI (μ b X : ℝ) (n : ℕ) :=
  ∫ u in (0:ℝ)..1, (transverseRate μ b X n u)^(-(5/2:ℝ))

private theorem rate_lower {μ b X : ℝ} (hm : 0<μ) (hb : 0<b) (hx : 0≤X)
    (n : ℕ) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    b*((n:ℝ)+1) ≤ transverseRate μ b X n u := by
  have h : level μ b (n+1) = level μ b n+2*b := by unfold level; push_cast; ring
  unfold transverseRate
  rw [h]
  have := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) hx
  nlinarith [level_lower hm hb n,hu.1]

theorem transverse_series {μ b X : ℝ} (hm : 0<μ) (hb : 0<b) (hx : 0≤X) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*transverseI μ b X n) := by
  have h (n : ℕ) : 0 ≤ transverseI μ b X n ∧
      transverseI μ b X n ≤ (b*((n:ℝ)+1))^(-(5/2:ℝ)) := by
    have lo (x) (hx' : x ∈ Icc (0:ℝ) 1) : 0<transverseRate μ b X n x :=
      lt_of_lt_of_le (by positivity) (rate_lower hm hb hx n x hx')
    constructor
    · exact intervalIntegral.integral_nonneg zero_le_one fun t ht => Real.rpow_nonneg (lo _ ht).le _
    have c : ContinuousOn (fun x => (transverseRate μ b X n x)^(-(5/2:ℝ))) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (show ContinuousOn (transverseRate μ b X n) _ by unfold transverseRate; fun_prop).rpow_const
        fun t ht => Or.inl (lo t ht).ne'
    unfold transverseI
    apply le_trans (intervalIntegral.integral_mono_on zero_le_one c.intervalIntegrable
      intervalIntegrable_const (fun x h => Real.rpow_le_rpow_of_nonpos
        (by positivity) (rate_lower hm hb hx n x h) (by norm_num : -(5/2:ℝ)≤0)))
    simp
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (h n).1) _
    ((level_sum hb (-(3/2)) (by norm_num)).mul_left b⁻¹)
  intro n
  apply le_trans (mul_le_mul_of_nonneg_left (h n).2 (by positivity))
  rw [show -(5/2:ℝ)= -(3/2:ℝ)-1 by norm_num,Real.rpow_sub_one (by positivity)]
  exact le_of_eq (by field_simp)

/-- Heat reduction with both orders of the neighboring-level transition,
the Landau degeneracy, and the two-dimensional free heat factor. -/
def transverseHeat (μ b X C r : ℝ) (n : ℕ) :=
  (C*r*(4*π)^2/(2*√π)) * (2*(2*b*((n:ℝ)+1))) * (b/(2*π)) * (1/(4*π)) *
    (∫ u in (0:ℝ)..1, ∫ T in Ioi (0:ℝ),
      T^((5/2:ℝ)-1)*exp (-(transverseRate μ b X n u*T)))

theorem transverse_response {μ b X : ℝ} (hm : 0<μ) (hb : 0<b) (hx : 0≤X) (C r : ℝ) :
    HasSum (fun n => transverseHeat μ b 0 C r n - transverseHeat μ b X C r n)
      (3*C*r*b^2*∑' n : ℕ, ((n:ℝ)+1)*(transverseI μ b 0 n-transverseI μ b X n)) := by
  have h : Gamma (5/2)=3/4*√π := by
    rw [show (5/2:ℝ)=1/2+1+1 by norm_num,Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
    ring
  have eqn (x : ℝ) (hxx : 0≤x) (n : ℕ) :
      transverseHeat μ b x C r n = 3*C*r*b^2*(((n:ℝ)+1)*transverseI μ b x n) := by
    have e (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
        (∫ T in Ioi (0:ℝ),T^((5/2:ℝ)-1)*exp (-(transverseRate μ b x n u*T))) =
          (transverseRate μ b x n u)^(-(5/2:ℝ))*(3/4*√π) := by
      rw [uIcc_of_le zero_le_one] at hu
      have hp := lt_of_lt_of_le (by positivity) (rate_lower hm hb hxx n u hu)
      rw [integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hp,h,one_div,
        Real.inv_rpow hp.le,Real.rpow_neg hp.le]
    unfold transverseHeat transverseI
    rw [intervalIntegral.integral_congr (show EqOn _ _ (uIcc (0:ℝ) 1) from e),intervalIntegral.integral_mul_const]
    field_simp
  simp_rw [eqn 0 le_rfl,eqn X hx,mul_sub]
  exact (((transverse_series hm hb le_rfl).sub (transverse_series hm hb hx)).hasSum.mul_left _).congr_fun
    (fun n => by simp only [mul_sub])

end UV.LateFinish
