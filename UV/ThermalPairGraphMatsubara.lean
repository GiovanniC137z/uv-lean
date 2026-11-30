import UV.ThermalPairGraphLines
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! Exact carrier-frequency sum of a single magnetic chord. -/

noncomputable section
namespace UV.ThermalPair.Graph
open Real MeasureTheory UV.SectorPlane Filter
open scoped Topology

private theorem lorentzian_summable_int {a : ℝ} (ha : 0<a) :
    Summable (fun n : ℤ => a^2/((n:ℝ)^2+a^2)) := by
  let g (n : ℤ) := (if n=0 then (1:ℝ) else 0) + a^2*(1/(n:ℝ)^2)
  have hg : Summable g :=
    (summable_of_ne_finset_zero (s := {0}) (by simp)).add
      ((Real.summable_one_div_int_pow.mpr (by decide : 1<2)).mul_left _)
  apply hg.of_nonneg_of_le (fun _ => by positivity)
  intro n
  by_cases h : n=0
  · subst n; simp [g,ha.ne']
  · have hn : (n:ℝ)≠0 := by exact_mod_cast h
    simp only [g,if_neg h,zero_add]
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_ne_zero hn)
      (le_add_of_nonneg_right (sq_nonneg _))

private theorem cotangent_lorentzian_sum {a : ℝ} (ha : 0<a) :
    (∑' n : ℤ, a^2/((n:ℝ)^2+a^2)) =
      π*a*((1+Real.exp (-2*π*a))/(1-Real.exp (-2*π*a))) := by
  let f (n : ℤ) := a^2/((n:ℝ)^2+a^2)
  let z : ℂ := Complex.I*(a:ℂ)
  have imz : z.im=a := by simp [z,Complex.mul_im]
  have hzin : z∈Complex.integerComplement := by
    rw [Complex.integerComplement.mem_iff]
    rintro ⟨n,hn⟩
    have h := congrArg Complex.im hn
    simp only [Complex.intCast_im,imz] at h
    exact ha.ne' h.symm
  have hz : z≠0 := Complex.integerComplement.ne_zero hzin
  have z2 : z^2 = -((a^2:ℝ):ℂ) := by
    dsimp only [z]
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  have both (n : ℕ+) : z*(1/(z-(n:ℂ))+1/(z+(n:ℂ)))=2*(f (n:ℤ):ℂ) := by
    have h₁ : z-(n:ℂ)≠0 := by
      intro e
      have hz' := congrArg Complex.im e
      simp only [Complex.sub_im,Complex.natCast_im,imz,sub_zero,Complex.zero_im] at hz'
      exact ha.ne' hz'
    have h₂ : z+(n:ℂ)≠0 := by
      intro e
      have hz' := congrArg Complex.im e
      simp only [Complex.add_im,Complex.natCast_im,imz,add_zero,Complex.zero_im] at hz'
      exact ha.ne' hz'
    have hprod : (z-(n:ℂ))*(z+(n:ℂ))=-((((n:ℝ)^2+a^2:ℝ)):ℂ) := by
      calc
        _ = z^2-(n:ℂ)^2 := by ring
        _ = _ := by rw [z2]; push_cast; ring
    calc
      _ = (2*z^2)/((z-(n:ℂ))*(z+(n:ℂ))) := by field_simp [h₁,h₂]; ring
      _ = _ := by
        rw [hprod,z2,mul_neg,neg_div_neg_eq]
        simp only [f,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_pow,Int.cast_natCast]
        push_cast
        ring
  have hs : Summable f := lorentzian_summable_int ha
  have hp : Summable (fun n : ℕ+ => f (n:ℤ)) :=
    hs.comp_injective (fun p q e => by exact_mod_cast e)
  have hsC := (Complex.ofRealCLM.hasSum hp.hasSum).tsum_eq
  have hsv : (∑' n : ℕ+, ((f (n:ℤ)):ℂ))=(↑(∑' n : ℕ+, f (n:ℤ)):ℂ) := hsC
  have hsum : (∑' n : ℤ,f n) = 1+(2:ℝ)*(∑' n : ℕ+,f (n:ℤ)) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (f := f) (by intro n; simp [f]) hs,
      nsmul_eq_mul,show f 0=1 by simp [f,ha.ne']]
    norm_num
  have adj : z*((π:ℂ)*Complex.cot ((π:ℂ)*z))=(((∑' n : ℤ,f n):ℝ):ℂ) := by
    rw [cot_series_rep hzin,mul_add,←tsum_mul_left,hsum]
    simp_rw [both]
    rw [mul_one_div_cancel hz,tsum_mul_left,hsv]
    push_cast
    ring
  have expEval : Complex.exp (2*(π:ℂ)*Complex.I*z)=(Real.exp (-2*π*a):ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    unfold z
    linear_combination (2*(π:ℂ)*(a:ℂ))*Complex.I_sq
  have hn : 1-Real.exp (-2*π*a)≠0 := by
    have h := Real.exp_lt_one_iff.mpr (show -2*π*a<0 by nlinarith [mul_pos pi_pos ha])
    linarith
  apply Complex.ofReal_injective
  rw [←adj,Complex.cot_pi_eq_exp_ratio,expEval]
  push_cast
  unfold z
  field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr hn]
  ring

/-- The normalized magnetic chord sum has the exact hyperbolic cotangent
factor at positive wave number and inverse temperature. -/
theorem magnetic_matsubara_sum {β d r : ℝ} (hβ : 0<β)
    (p : OrderedHopWinding) (hk : 0<radius d p) :
    (∑' n, magneticLine (2*π/β) d r (n,p))/β =
      (radius d p/2)*Real.exp (-(2*r)*radius d p) *
        ((1+Real.exp (-β*radius d p))/(1-Real.exp (-β*radius d p))) := by
  let k := radius d p
  let t := 2*π/β
  let a := k/t
  have ht : 0<t := by dsimp [t]; positivity
  have ha : 0<a := div_pos hk ht
  have eq (n : ℤ) : magneticLine t d r (n,p)=
      Real.exp (-(2*r)*k)*(a^2/((n:ℝ)^2+a^2)) := by
    have pos : 0<(t*(n:ℝ))^2+k^2 := by exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hk)
    have pos' : 0<(n:ℝ)^2+a^2 := by positivity
    change k^2*Real.exp (-(2*r)*k)/((t*(n:ℝ))^2+k^2) = _
    apply (div_eq_iff pos.ne').2
    have ea : k=t*a := by dsimp only [a]; field_simp
    rw [show k^2=(t*a)^2 by rw [←ea],mul_pow,mul_pow,←mul_add]
    field_simp [pos'.ne']
  change (∑' n,magneticLine t d r (n,p))/β = _
  simp_rw [eq]
  rw [tsum_mul_left,cotangent_lorentzian_sum ha]
  have aeq : -2*π*a = -β*k := by dsimp [a,t]; field_simp [hβ.ne',pi_pos.ne']
  have scale : π*a/β=k/2 := by dsimp [a,t]; field_simp [hβ.ne',pi_pos.ne']
  rw [aeq]
  calc
    _ = (π*a/β)*Real.exp (-(2*r)*k)*((1+Real.exp (-β*k))/(1-Real.exp (-β*k))) := by ring
    _ = _ := by rw [scale]

private theorem coth_exp_ratio {x : ℝ} (hx : 0<x) :
    cosh x/sinh x=(1+exp (-2*x))/(1-exp (-2*x)) := by
  have h : exp (-2*x)=exp (-x)/exp x := by rw [←exp_sub]; congr 1; ring
  have hn : exp x-exp (-x)≠0 := (sub_pos.mpr (exp_lt_exp.mpr (by linarith))).ne'
  have hd : 1-exp (-x)/exp x≠0 := by
    apply (sub_pos.mpr ((div_lt_one (exp_pos _)).2 (exp_lt_exp.mpr (by linarith)))).ne'
  rw [Real.cosh_eq,Real.sinh_eq,h]
  field_simp [hn,hd,(exp_pos x).ne']

/-- The manuscript's thermal chord, with coth written as cosh divided by
sinh, including the normalization by the inverse temperature. -/
theorem magnetic_matsubara_coth {β d r : ℝ} (hβ : 0<β)
    (p : OrderedHopWinding) (hk : 0<radius d p) :
    (∑' n, magneticLine (2*π/β) d r (n,p))/β =
      (radius d p/2)*exp (-(2*r)*radius d p) *
        (cosh (β*radius d p/2)/sinh (β*radius d p/2)) := by
  rw [magnetic_matsubara_sum hβ p hk,coth_exp_ratio (half_pos (mul_pos hβ hk)),
    show -2*(β*radius d p/2) = -β*radius d p by ring]

/-- At fixed nonzero spatial momentum the normalized thermal frequency
sum tends to the zero-temperature frequency integral. -/
theorem magnetic_matsubara_zero_temperature (d r : ℝ) (p : OrderedHopWinding)
    (hk : 0<radius d p) :
    Tendsto (fun β : ℝ => (∑' n, magneticLine (2*π/β) d r (n,p))/β) atTop
      (𝓝 ((radius d p/2)*exp (-(2*r)*radius d p))) := by
  let k := radius d p
  let W := (k/2)*exp (-(2*r)*k)
  have hexp : Tendsto (fun β : ℝ => exp (-β*k)) atTop (𝓝 0) := by
    have h : Tendsto (fun β : ℝ => (-k)*β) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hk)
    simpa only [Function.comp_def,mul_comm (-k),mul_neg,neg_mul] using tendsto_exp_atBot.comp h
  have hratio : Tendsto (fun β : ℝ => (1+exp (-β*k))/(1-exp (-β*k))) atTop (𝓝 1) := by
    simpa only [add_zero,sub_zero,div_one] using
      (tendsto_const_nhds.add hexp).div (tendsto_const_nhds.sub hexp)
        (show (1:ℝ)-0≠0 by norm_num)
  have hprod : Tendsto (fun β : ℝ => W*((1+exp (-β*k))/(1-exp (-β*k)))) atTop (𝓝 W) := by
    simpa only [mul_one] using hratio.const_mul W
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (magnetic_matsubara_sum hβ p hk).symm

end UV.ThermalPair.Graph
