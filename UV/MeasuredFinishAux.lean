import UV.MeasuredFinishSpin
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Boundary phases, the Jacobi link and angular channel tests. -/
noncomputable section
namespace UV.MeasuredFinish
open Real MeasureTheory Set Filter
open scoped ComplexConjugate RealInnerProductSpace

theorem hermitian_phase (α β : ℝ) (z : ℂ) :
    let f := fun r s : ℝ => -Complex.I * Complex.exp (-Complex.I * ↑(r+s));
    -(f α β*z-conj (f β α*conj z))/(2*Complex.I)=(cos (α+β):ℂ)*z := by
  intro f
  simp only [f,Complex.ofReal_add,map_mul,
    starRingEnd_self_apply,map_neg,Complex.conj_I,←Complex.exp_conj]
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  field_simp
  ring_nf
  simp [mul_add]

theorem negative_phase {r s : ℝ} (hr : 0<r-s) (hs : r-s<π)
    {u v : ℂ} (hu : u≠0) (hv : v≠0) :
    let A := ‖u‖^2*cos (2*r)
    let D := ‖v‖^2*cos (2*s)
    let B := u*conj v*(cos (r+s):ℂ)
    A*D - ‖B‖^2 = -‖u*v‖^2*sin (r-s)^2 ∧ A*D-‖B‖^2<0 := by
  intro A D B
  have h : cos (2*r)*cos (2*s) - cos (r+s)^2 = -sin (r-s)^2 := by
    rw [cos_two_mul,cos_two_mul,cos_add,sin_sub]
    rw [sub_sq,sub_sq]
    simp only [mul_pow,sin_sq]
    ring
  have e : A*D - ‖B‖^2 = -‖u*v‖^2*sin (r-s)^2 := by
    dsimp only [A,D,B]
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,norm_eq_abs,
      mul_pow,sq_abs]
    linear_combination (‖u‖^2*‖v‖^2)*h
  refine ⟨e,?_⟩
  rw [e]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (mul_ne_zero hu hv)))) (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hr hs))

theorem remainder_split {E : Type*} [AddCommGroup E] (P C F : E) :
    P-F = (P-C)+(C-F) := by abel

theorem jacobi_eliminate {H : Type*} [AddCommGroup H] [Module ℂ H]
    (T R : H →ₗ[ℂ] H) (left : ∀ u,R (T u)=u) (u : H) (L : H →ₗ[ℂ] ℂ)
    (a₀ a₁ b₀ b₁ g z x y : ℂ) (w : H) (hb : b₀≠0)
    (h₀ : (a₀-z)*x+b₀*y=1) (h₁ : b₀*x+(a₁-z)*y+g*b₁*L w=0)
    (h₂ : T w=-(g*b₁*y) • u) :
    let t := L (R u)
    let p := (a₀-z)*(a₁-z)-b₀^2
    p-(a₀-z)*g^2*b₁^2*t ≠ 0 ∧
    x=(a₁-z-g^2*b₁^2*t)/(p-(a₀-z)*g^2*b₁^2*t) := by
  intro t p
  have e := congrArg R h₂
  rw [left,map_smul] at e
  rw [e,map_smul,smul_eq_mul] at h₁
  have ex : x*(p-(a₀-z)*g^2*b₁^2*t)=a₁-z-g^2*b₁^2*t := by
    dsimp [p,t]
    linear_combination (a₁-z-g^2*b₁^2*L (R u))*h₀ - b₀*h₁
  have hp : p-(a₀-z)*g^2*b₁^2*t≠0 := by
    intro h
    rw [h,mul_zero] at ex
    apply pow_ne_zero 2 hb
    unfold p at h
    linear_combination -h - (a₀-z)*ex
  exact ⟨hp,(eq_div_iff hp).mpr ex⟩

theorem jacobi_fourth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T T₀ : E →ₗ[ℝ] E) (e f u : E) (hu : ‖u‖=1) (he : ⟪e,u⟫=0) (hf : ⟪f,u⟫=0)
    (a b c d g : ℝ) (h : T e=a • e+b • f) (h₀ : T₀ e=a • e+b • f)
    (h' : T f=b • e+c • f+(g*d) • u) (h'₀ : T₀ f=b • e+c • f) :
    ‖T (T e)‖^2 - ‖T₀ (T₀ e)‖^2=g^2*b^2*d^2 := by
  simp only [h,h₀,map_add,map_smul,h',h'₀,smul_add,←add_assoc]
  rw [norm_add_sq_real]
  simp only [inner_add_left,real_inner_smul_left,real_inner_smul_right,he,hf,mul_zero,
    add_zero,norm_smul,norm_eq_abs,hu,mul_one,mul_pow,sq_abs]
  ring

theorem shifted_heat_norm (ι : Type*) [Fintype ι] (v : ℝ) (k : ι→ℝ) (P : ι→ℂ) :
    ‖Complex.exp (-v * ∑ i, ((k i:ℂ)+P i)^2)‖ =
      exp (v*∑ i,(P i).im^2) * exp (-v*∑ i,(k i+(P i).re)^2) := by
  rw [Complex.norm_exp,←exp_add]
  congr 1
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,Complex.re_sum,pow_two,Complex.add_re,
    Complex.add_im,zero_add,Finset.sum_sub_distrib]
  ring

theorem neumann_sum {s : ℝ} (hs : 0<s) :
    Summable (fun j : ℕ => 1/(1+s*(1+π^2*(j:ℝ)^2)^2)) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1< (4:ℕ))).mul_left (1/(s*π^4))
  refine Summable.of_norm_bounded_eventually h ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  have hj' : (0:ℝ)<j := by exact_mod_cast hj
  rw [norm_eq_abs,abs_of_nonneg (by positivity)]
  field_simp
  nlinarith [show 0≤s*π^2*(j:ℝ)^2 by positivity]

theorem angular_odd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Ω → Ω) (ha : MeasurePreserving A μ μ) (inv : ∀ v,A (A v)=v)
    (f V : Ω → ℝ) (mf : Measurable f) (mv : Measurable V)
    (odd : ∀ v,V (A v) = - V v) :
    (∫ v, f v * V v * f (A v) ∂μ) = 0 := by
  let g := fun v => f v*V v*f (A v)
  have mg : Measurable g := (mf.mul mv).mul (mf.comp ha.measurable)
  have e : (∫ v, g (A v) ∂μ) = ∫ v,g v ∂μ := by
    rw [←integral_map ha.measurable.aemeasurable mg.aestronglyMeasurable,ha.map_eq]
  have h : (fun v => g (A v)) = fun v => -g v := by
    ext v
    simp only [g,inv,odd]; ring
  rw [h,integral_neg] at e
  change (∫ v,g v ∂μ) = 0
  linarith

end UV.MeasuredFinish
