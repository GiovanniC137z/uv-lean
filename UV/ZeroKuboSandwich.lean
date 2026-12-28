import UV.ZeroKuboTilt

/-! The product of opposite source tilts satisfies two sharp
Gaussian bounds. The lower bound uses only a translation and an
integrated arithmetic-geometric mean inequality. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {V : Cube n → ℝ} {δ : ℝ}

theorem weighted_mean {a b c r s : ℝ} (hr : 0<r) (hs : 0<s)
    (ha : 0<a) (hb : 0<b) (hc : c^2≤a*b) :
    2*Real.sqrt (r*s)*c ≤ s*a+r*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hr.le hs.le)]
  nlinarith [sq_nonneg (s*a-r*b),mul_le_mul_of_nonneg_left hc (mul_pos hr hs).le]

theorem integrated_mean {f g h : Cube n → ℝ} (hf : Light f) (hg : Light g)
    (hh : Light h) (p : Cube n) (he : ∀ x,h x^2≤f (x+p)*g (x-p)) :
    (∫ x,h x)^2 ≤ (∫ x,f x)*(∫ x,g x) := by
  let r := ∫ x,f x
  let s := ∫ x,g x
  have hr : 0<r := integral_pos_of_integrable_nonneg_nonzero hf.cont (light_int hf)
    (fun x => (hf.pos x).le) (hf.pos 0).ne'
  have hs : 0<s := integral_pos_of_integrable_nonneg_nonzero hg.cont (light_int hg)
    (fun x => (hg.pos x).le) (hg.pos 0).ne'
  have hi := (light_int hf).comp_add_right p
  have hj := (light_int hg).comp_sub_right p
  have h₁ := integral_mono ((light_int hh).const_mul (2*Real.sqrt (r*s)))
    ((hi.const_mul s).add (hj.const_mul r))
    (fun x => weighted_mean hr hs (hf.pos _) (hg.pos _) (he x))
  simp only [Pi.add_apply] at h₁
  rw [integral_add (hi.const_mul s) (hj.const_mul r),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_add_right_eq_self,integral_sub_right_eq_self] at h₁
  have h₂ : 2*Real.sqrt (r*s)*(∫ x,h x)≤s*r+r*s := h₁
  have ht := Real.sqrt_pos.mpr (mul_pos hr hs)
  have hu : (∫ x,h x)≤Real.sqrt (r*s) := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith [Real.sq_sqrt (mul_pos hr hs).le]
  exact (pow_le_pow_left₀ (integral_nonneg fun _ => (hh.pos _).le) hu 2).trans_eq
    (Real.sq_sqrt (mul_pos hr hs).le)

variable (hv : BoundedLog V) (hd : Curvature V δ) (u : Cube n) (t : ℝ)
def comparison (V : Cube n → ℝ) (u : Cube n) (t a : ℝ) :=
  Real.exp (freePrice u t a)*Z V u 0 ^2
def twoTilts (V : Cube n → ℝ) (u : Cube n) (t : ℝ) := Z V u t*Z V u (-t)

theorem price_eq (a : ℝ) :
    comparison V u t a=(∫ x,Real.exp (freePrice u t a/2)*tilt V u 0 x)^2 := by
  rw [comparison,integral_const_mul,mul_pow,← Real.exp_nat_mul,Z]
  norm_num
  left
  ring

include hv hd
theorem tilt_upper (hδ : δ<1) : twoTilts V u t≤comparison V u t (1-δ) := by
  rw [price_eq]
  apply midpoint_cube (tilt_light hv u t) (tilt_light hv u (-t))
    (light_scale (tilt_light hv u 0) (Real.exp_pos _))
  intro x y
  let p : Cube n := fun i => (x i-y i)/2
  have hx : midpoint x y+p=x := by ext; simp only [Pi.add_apply,midpoint,p];ring
  have hy : midpoint x y-p=y := by ext; simp only [Pi.sub_apply,midpoint,p];ring
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  have he := exponent_pair V u (midpoint x y) p t
  rw [hx,hy] at he
  have hu := (abs_le.mp (hd (midpoint x y) p)).2
  rw [hx,hy] at hu
  linarith [optimized u p t (sub_pos.mpr hδ)]

theorem tilt_lower (hδ : 0≤δ) : comparison V u t (1+δ)≤twoTilts V u t := by
  rw [price_eq]
  let p := (t/(1+δ)) • u
  apply integrated_mean (tilt_light hv u t) (tilt_light hv u (-t))
    (light_scale (tilt_light hv u 0) (Real.exp_pos _)) p
  intro x
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  have ht : 2*t*probe u p-(1+δ)*quad p=freePrice u t (1+δ) :=
    optimum u t (by positivity)
  linarith [exponent_pair V u x p t,(abs_le.mp (hd x p)).1]

end UV.SlabPhoton
