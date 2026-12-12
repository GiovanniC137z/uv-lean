import UV.DiracCrossedMark
import UV.ContinueFiveBallSharp

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open DiracTransfer

theorem next_index {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    normalBallCosineCurvature a u + normalBallCosine a u = normalBallCosine (a+1) u := by
  have hw := normal_section_weight_continuous ha
  unfold normalBallCosineCurvature normalBallCosine
  rw [←intervalIntegral.integral_add
    ((show Continuous (fun t => -(t^2)*normalBallSectionWeight a t*cos (u*t)) by fun_prop).intervalIntegrable ..)
    ((show Continuous (fun t => normalBallSectionWeight a t*cos (u*t)) by fun_prop).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
  have h : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  dsimp only [normalBallSectionWeight]
  rw [Real.rpow_add_one' h (by linarith)]
  ring

def c (a : ℝ) := -(2*(a+1))⁻¹
def raised (a A : ℝ) (u : ℝ) := A*normalBallCosine a u

theorem raised_deriv {a : ℝ} (ha : 0 ≤ a) (A u : ℝ) :
    HasDerivAt (raised a A) (u * raised (a+1) (A*c a) u) u := by
  have ho := normal_ball_cosine_ode ha u
  rw [next_index ha] at ho
  unfold raised
  convert ((normal_ball_cosine_derivatives ha u).1.const_mul A) using 1
  have h : 0 < a+1 := by linarith
  unfold c
  field_simp
  linear_combination -A*ho

theorem raised_decay {a : ℝ} (ha : 8 ≤ a) (A : ℝ) (n : ℕ) (hn : n ≤ 5) :
    IntegrableOn (fun u => u^n*raised a A u) (Ioi 0) ∧
    Tendsto (fun u => u^n*raised a A u) atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := normal_ball_cosine_decay (by linarith : 0 ≤ a)
  have hc : Continuous (fun u => u^n*raised a A u) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (continuousAt_id.pow n).mul (raised_deriv (by linarith : 0 ≤ a) A x).continuousAt
  have hb (u : ℝ) (hu : 1 ≤ u) :
      ‖u^n*raised a A u‖ ≤ (|A| * B)*u^(-2:ℝ) := by
    have hu' : 0 < u := by linarith
    have hd : u^(n+2) ≤ u^(a+1) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hu
      have hn' : (n:ℝ) ≤ 5 := by exact_mod_cast hn
      push_cast
      linarith
    have hh := (h u hu).trans (div_le_div_of_nonneg_left hB.le (by positivity) hd)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < u^n),raised,abs_mul,
      Real.rpow_neg hu'.le,Real.rpow_two]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (abs_nonneg A))
      (pow_nonneg hu'.le n))
    rw [pow_add]
    exact le_of_eq (by field_simp)
  constructor
  · have ht : IntegrableOn (fun u => u^n*raised a A u) (Ioi 1) := by
      apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1)
        zero_lt_one).integrable.const_mul (|A| * B)).mono' hc.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hb u (mem_Ioi.mp hu).le
    exact (integrableOn_union.mpr ⟨hc.continuousOn.integrableOn_compact
      (isCompact_Icc (a:=(0:ℝ)) (b:=1)),ht⟩).mono_set (by intro v; simp; grind)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).const_mul (|A| * B)
  rw [mul_zero] at ht
  exact squeeze_zero_norm' ((eventually_ge_atTop (1:ℝ)).mono hb) ht


def chordIntegrand (f : ℝ → ℝ) (u : ℝ) :=
  u/4*deriv (deriv f) u + u^2/12*deriv (deriv (deriv f)) u

theorem chord_coefficient {a : ℝ} (ha : 8 ≤ a) (A : ℝ)
    (hz : raised a A 0 = 1) :
    IntegrableOn (chordIntegrand (raised a A)) (Ioi 0) ∧
    -(4/3:ℝ)*(∫ u in Ioi (0:ℝ), chordIntegrand (raised a A) u) = -1/9 := by
  let f := raised a A
  let g := raised (a+1) (A*c a)
  let l := raised (a+1+1) (A*c a*c (a+1))
  let w := raised (a+1+1+1) (A*c a*c (a+1)*c (a+1+1))
  have df (u : ℝ) : HasDerivAt f (u*g u) u := raised_deriv (by linarith : 0 ≤ a) _ _
  have dg (u : ℝ) : HasDerivAt g (u*l u) u := raised_deriv (by linarith : 0 ≤ a+1) _ _
  have dl (u : ℝ) : HasDerivAt l (u*w u) u := raised_deriv (by linarith : 0 ≤ a+1+1) _ _
  have hf : deriv f = fun u => u*g u := funext fun u => (df u).deriv
  have hf' : deriv (deriv f) = fun u => g u + u^2*l u := by
    rw [hf]
    funext u
    convert ((hasDerivAt_id' u).mul (dg u)).deriv using 1
    ring
  have hf'' : deriv (deriv (deriv f)) = fun u => 3*u*l u+u^3*w u := by
    rw [hf']
    funext u
    convert ((dg u).add ((hasDerivAt_pow 2 u).mul (dl u))).deriv using 1
    norm_num; ring
  have eq (u) : chordIntegrand f u = (u^1*g u)/4 + (u^3*l u)/2 + (u^5*w u)/12 := by
    rw [chordIntegrand,hf'',hf']
    ring
  have h1 (n : ℕ) (hn : n ≤ 5) := raised_decay (by linarith : 8 ≤ a+1) (A*c a) n hn
  have h2 (n : ℕ) (hn : n ≤ 5) := raised_decay (by linarith : 8 ≤ a+1+1) (A*c a*c (a+1)) n hn
  have h3 := raised_decay (by linarith : 8 ≤ a+1+1+1) (A*c a*c (a+1)*c (a+1+1)) 5 le_rfl
  have hi : IntegrableOn (chordIntegrand f) (Ioi 0) := by
    rw [funext eq]
    exact (((h1 1 (by decide)).1.integrable.div_const 4).add
      ((h2 3 (by decide)).1.integrable.div_const 2)).add (h3.1.integrable.div_const 12)
  let G (u : ℝ) := (2*(u^2*g u)+u^4*l u-f u)/12
  have hd (u : ℝ) : HasDerivAt G (chordIntegrand f u) u := by
    rw [eq]
    convert (((((hasDerivAt_pow 2 u).mul (dg u)).const_mul 2).add
      ((hasDerivAt_pow 4 u).mul (dl u))).sub (df u)).div_const 12 using 1
    norm_num; ring
  have h0 : Tendsto f atTop (𝓝 0) := by simpa [f] using
    (raised_decay ha A 0 (by decide)).2
  have ht : Tendsto G atTop (𝓝 0) := by
    simpa [G,g,l] using (((((h1 2 (by decide)).2.const_mul 2).add
      (h2 4 (by decide)).2).sub h0).div_const 12)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hi ht
  refine ⟨hi,?_⟩
  rw [he]
  norm_num [G,f,hz]

theorem virial_248 :
    IntegrableOn (chordIntegrand ballMark) (Ioi 0) ∧
    -(4/3:ℝ)*(∫ u in Ioi (0:ℝ), chordIntegrand ballMark u) = -1/9 := by
  let B := (volume (ball (0:NormalBall 248) 1)).toReal⁻¹ *
    volume.real (ball (0:NormalBall 247) 1)
  have h : ballMark = raised (247/2) B := by
    funext u
    simpa only [ballMark,raised,B,Nat.cast_ofNat] using normal_ball_axis_characteristic 246 u
  rw [h]
  exact chord_coefficient (by norm_num) _ (by rw [←h,ballMark_zero])

end UV.PairPlane
