import UV.HeatBulkSecond

/-! The geometric mean of the opposite exponential tilts gives the same quadratic limit without a normalization ambiguity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

def root (V:Cube n→ℝ) (u:Cube n) (t:ℝ):=√(twoTilts V u t)
def quotient (f:ℝ→ℝ) (r t:ℝ):=2*(f t-r)/t^2

variable (hv:BoundedLog V) (u:Cube n)
include hv
theorem root_sq (t:ℝ):root V u t^2=twoTilts V u t:=
  Real.sq_sqrt (mul_nonneg (Z_pos hv u _).le (Z_pos hv u _).le)
theorem root_zero:root V u 0=Z V u 0:=by
  rw [root,twoTilts,neg_zero,←sq,Real.sqrt_sq (Z_pos hv u 0).le]

theorem root_limit:
    Tendsto (quotient (root V u) (Z V u 0))
      (𝓝[≠] 0) (𝓝 (connected V u*Z V u 0)):=by
  have p:=Z_pos hv u 0
  have r:Tendsto (root V u) (𝓝[≠] 0) (𝓝 (Z V u 0)):=by
    rw [←root_zero hv]
    exact ((opposite_step hv u 0).continuousAt.sqrt).continuousWithinAt
  have h:=((product_ratio hv u).const_mul 2).div (r.add_const (Z V u 0))
    (by positivity : Z V u 0+Z V u 0≠0)
  rw [show 2*(connected V u*Z V u 0^2)/(Z V u 0+Z V u 0)=connected V u*Z V u 0 by field_simp;ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have k:root V u t+Z V u 0≠0:=(add_pos_of_nonneg_of_pos (sqrt_nonneg _) p).ne'
  have j:t≠0:=ht
  simp only [Pi.div_apply]
  rw [quotient,←root_sq hv]
  field_simp
  ring

end Source
end UV.HeatBulk
