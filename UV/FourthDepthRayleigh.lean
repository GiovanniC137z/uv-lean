import UV.MeasuredFinishAux

/-! Fourth-depth spectral gap in the real symmetric phase coordinates. -/
noncomputable section
namespace UV.FourthDepth
open Real Set

/-- Along (1,1) the exponent Q/2 is 1/8. On its orthogonal
complement the factor is the identity. Thus both diagonal changes and
both off-diagonal entries are d/2. -/
def delta (a u : ℝ) := ((4*a-u)/(3*a-u)) ^ ((8 : ℝ)⁻¹)-1

/-- Spectral calculus of Q/2 on the symmetric and antisymmetric coordinates.
The first output is Q/2 acting on the input, the second is G − I.
The component norm estimate therefore applies to the actual middle factor. -/
theorem middle (a u x y : ℝ) :
    let r := (4*a-u)/(3*a-u)
    let s := (x+y)/2
    let t := (x-y)/2
    (1/8:ℝ)*s+0*t = (x+y)/16 ∧
    (1/8:ℝ)*s-0*t = (x+y)/16 ∧
    r^((8:ℝ)⁻¹)*s + r^(0:ℝ)*t - x = delta a u/2*(x+y) ∧
    r^((8:ℝ)⁻¹)*s - r^(0:ℝ)*t - y = delta a u/2*(x+y) := by
  simp only [delta,rpow_zero]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem margin {a u : ℝ} (_ha : 0<a) (_hu : a<u) (hv : u<2*a) :
    0 ≤ delta a u ∧
    cos (3*π/8) - ((2:ℝ)^((8:ℝ)⁻¹)-1) ≤ cos (3*π/8) - delta a u ∧
    0 < cos (3*π/8) - ((2:ℝ)^((8:ℝ)⁻¹)-1) := by
  have hp : 0<3*a-u := by linarith
  have hl : 1 ≤ (4*a-u)/(3*a-u) := (le_div_iff₀ hp).mpr (by linarith)
  have hr : (4*a-u)/(3*a-u) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨sub_nonneg.mpr (one_le_rpow hl (by norm_num)),
    sub_le_sub_left (sub_le_sub_right (rpow_le_rpow (by linarith) hr (by norm_num)) _) _, ?_⟩
  have hn : (2:ℝ)^((8:ℝ)⁻¹)<5/4 := by
    by_contra! he
    have h := pow_le_pow_left₀ (by norm_num) he 8
    have h' := rpow_inv_natCast_pow (x:=(2:ℝ)) (n:=8) (by norm_num) (by norm_num)
    norm_num at h'
    rw [←one_div ((8:ℝ)),h'] at h
    norm_num at h
  have hs : √(2-√2)>1/2 := by
    have h : √2 < 3/2 := by nlinarith [sq_sqrt (show (0:ℝ)≤2 by norm_num)]
    nlinarith [sq_sqrt (show 0≤2-√2 by linarith),sqrt_nonneg (2-√2)]
  rw [show 3*π/8 = π/2-π/8 by ring,cos_pi_div_two_sub,sin_pi_div_eight]
  linarith

/-- Induced Euclidean norm via its sharp bound on the two outputs. -/
theorem norm_delta {d : ℝ} (hd : 0≤d) :
    IsLeast {k : ℝ | 0≤k ∧ ∀ x y : ℝ,
      2*(d/2*(x+y))^2 ≤ k^2*(x^2+y^2)} d := by
  refine ⟨⟨hd,fun x y => ?_⟩,fun k hk => ?_⟩
  · nlinarith [sq_nonneg (d*(x-y))]
  · nlinarith [hk.1,hk.2 1 1]

/-- Rayleigh lower bound for the Hermitian real part of UGU,
whose entries are real by the phase formula. -/
theorem rayleigh {d : ℝ} (hd : 0≤d) (x y : ℝ) :
    (cos (3*π/8)-d)*(x^2+y^2) ≤
      (1+d/2)*cos (3*π/8)*x^2 +
      d*cos (5*π/16)*x*y +
      (1+d/2)*cos (π/4)*y^2 := by
  have he : cos (3*π/8) ≤ cos (π/4) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])
  have h : 0 ≤ cos (3*π/8) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have hxy : -(x^2+y^2) ≤ cos (5*π/16)*x*y := by
    have hh := abs_cos_le_one (5*π/16)
    have hm := mul_le_mul_of_nonneg_right hh (abs_nonneg (x*y))
    rw [← abs_mul,←mul_assoc,one_mul] at hm
    have hp := (abs_le.mp hm).1
    have hb : |x*y| ≤ x^2+y^2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x+y)],by nlinarith [sq_nonneg (x-y)]⟩
    exact (neg_le_neg hb).trans hp
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg y),
    mul_le_mul_of_nonneg_left hxy hd,mul_nonneg (mul_nonneg hd h) (sq_nonneg x),
    mul_nonneg (mul_nonneg hd (h.trans he)) (sq_nonneg y)]

theorem eigen_floor {a u x y l : ℝ} (ha : 0<a) (hu : a<u) (hv : u<2*a)
    (hn : 0<x^2+y^2)
    (hx : (1+delta a u/2)*cos (3*π/8)*x+delta a u/2*cos (5*π/16)*y=l*x)
    (hy : delta a u/2*cos (5*π/16)*x+(1+delta a u/2)*cos (π/4)*y=l*y) :
    cos (3*π/8) - delta a u ≤ l ∧ 0 < l := by
  obtain ⟨hd,hh,hp⟩ := margin ha hu hv
  have h : cos (3*π/8) - delta a u ≤ l := by
    apply le_of_mul_le_mul_right _ hn
    apply (rayleigh hd x y).trans
    exact le_of_eq (by linear_combination x*hx+y*hy)
  exact ⟨h,hp.trans_le (hh.trans h)⟩

end UV.FourthDepth
