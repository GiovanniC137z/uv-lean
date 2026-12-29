import UV.HeatBulkExtrapolate

/-! Completing the Gaussian square while keeping the entire central interaction mark at the deterministic shifted argument. The price left over is quadratic in the curvature constant. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

theorem choose_scale (d:0<δ) (b:δ≤1/8):∃ N:ℕ,0<(N:ℝ) ∧ 1≤8*δ*N ∧ 3*δ*N≤1:=by
  let x:=1/(8*δ)
  have p:0<x:=by unfold x;positivity
  refine ⟨⌈x⌉₊,p.trans_le (Nat.le_ceil _),?_,?_⟩
  · simpa [mul_comm] using (div_le_iff₀ (by positivity:0<8*δ)).mp (Nat.le_ceil x)
  have f:=mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one p.le).le d.le
  rw [mul_add,show δ*x=1/8 by unfold x;field_simp,mul_one] at f
  linarith

theorem displace (h:Curvature V δ) (d:0≤δ) (e:δ≤1/8) (x a b:Cube n):
    diff V x (a+b)≤diff V x a+24*δ^2*quad a+quad b:=by
  rcases d.eq_or_lt with d|d
  · subst δ
    have w (y:Cube n):diff V x y=0:=abs_nonpos_iff.mp (by simpa [diff] using h x y)
    simpa [w] using quad_nonneg b
  obtain ⟨N,p,l,r⟩:=choose_scale d e
  have v:=extrapolate h x a b N
  have k:=quad_nonneg (a-(N:ℝ) • b)
  have f:=even_quad a ((N:ℝ) • b)
  rw [quad_smul] at f
  have g:diff V x (a+(N:ℝ) • b)≤δ*(2*quad a+2*(N:ℝ)^2*quad b):=
    (abs_le.mp (h x _)).2.trans (mul_le_mul_of_nonneg_left (by linarith only [f,k]) d.le)
  have t: -(δ*quad a)≤diff V x a:=(abs_le.mp (h x _)).1
  have L:=mul_le_mul_of_nonneg_right l (mul_nonneg d.le (quad_nonneg a))
  have R:=mul_le_mul_of_nonneg_right r (mul_nonneg p.le (quad_nonneg b))
  apply le_of_mul_le_mul_left _ p
  linarith only [v,g,t,L,R,mul_nonneg (mul_nonneg p.le d.le) (quad_nonneg b)]

theorem gaussian_correct (h:Curvature V δ) (d:0≤δ) (e:δ≤1/8) (x u r:Cube n) (t:ℝ):
    diff V x r+(2*t*probe u r-quad r)≤diff V x (t • u)+t^2*quad u*(1+24*δ^2):=by
  have l:=displace h d e x (t • u) (r-t • u)
  rw [add_sub_cancel,quad_smul,quad_gap] at l
  linarith only [l]

end Source
end UV.HeatBulk
