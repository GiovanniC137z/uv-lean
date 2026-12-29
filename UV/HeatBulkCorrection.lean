import UV.HeatBulkCentered

/-! For the normalized finite Gaussian law, an absolute bound on the mean central difference supplies the first correction with a uniform error. No differentiability of the random-background log or score inequality is assumed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

def Replaces (V:Cube n→ℝ) (u:Cube n) (g:ℝ→ℝ) (r:ℝ):Prop:=
  ∀ t,|bill V u t-g t*Z V u 0|≤r*t^2*Z V u 0

theorem correction (hv:BoundedLog V) (u:Cube n) (d:0≤δ) (e:δ≤1/8) (h:Curvature V δ)
    {g:ℝ→ℝ} {B r:ℝ} (y:Replaces V u g r)
    (w:Tendsto (fun t=>g t/t^2) (𝓝[≠] 0) (𝓝 B)):
    |connected V u-quad u-B|≤r+24*δ^2*quad u:=by
  have z:=Z_pos hv u 0
  let c:=quad u*(1+24*δ^2)
  have s:=((root_limit hv u).sub (w.mul_const (Z V u 0)))
  have v:Tendsto (fun t=>quotient (root V u) (Z V u 0) t-g t/t^2*Z V u 0) (𝓝[≠] 0)
      (𝓝 (connected V u*Z V u 0-B*Z V u 0)):=s
  have k:∀ᶠ t in 𝓝[≠] (0:ℝ),|bill V u t/t^2-g t/t^2*Z V u 0|≤r*Z V u 0:=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have p:=sq_pos_of_ne_zero (show t≠0 from ht)
    rw [div_mul_eq_mul_div,←sub_div,abs_div,abs_of_pos p,div_le_iff₀ p]
    exact (y t).trans_eq (by ring)
  have a:=le_of_tendsto ((net_limit h hv u (quad u)).sub v) (b:=r*Z V u 0) (by
    filter_upwards [k] with t ht
    linarith only [(root_between h hv u d e t).1,(abs_le.mp ht).1])
  have b:=le_of_tendsto (v.sub (net_limit h hv u c)) (b:=r*Z V u 0) (by
    filter_upwards [k] with t ht
    unfold c
    linarith only [(root_between h hv u d e t).2,(abs_le.mp ht).2])
  unfold c at b
  have f:=mul_nonneg (mul_nonneg (sq_nonneg δ) (quad_nonneg u)) z.le
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ z <;> linarith only [a,b,f]

end Source
end UV.HeatBulk
