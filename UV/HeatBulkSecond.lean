import UV.ZeroKuboComparison
import Mathlib.Analysis.Calculus.LHopital

/-! Reading the connected covariance from the opposite-source product. Only the second derivative at zero is required. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

theorem second_ratio {f g:ℝ→ℝ} {L:ℝ}
    (df:∀ t,HasDerivAt f (g t) t) (dg:HasDerivAt g (2*L) 0) (z:g 0=0):
    Tendsto (fun t=>(f t-f 0)/t^2) (𝓝[≠] 0) (𝓝 L):=by
  refine HasDerivAt.lhopital_zero_nhdsNE (f':=g) (g':=fun x=>2*x)
    (.of_forall fun t=>(df t).sub_const _)
    (.of_forall fun t=>by simpa using (hasDerivAt_id' t).pow 2) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t h
    exact mul_ne_zero (by norm_num) (show t≠0 from h)
  · simpa using ((df 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub_const (f 0)
  · simpa using ((show Tendsto (fun x:ℝ=>x) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).pow 2)
  have l:=(hasDerivAt_iff_tendsto_slope.mp dg).div_const (2:ℝ)
  simp only [slope_def_field,z,sub_zero] at l
  convert l using 1
  · ext x;ring
  · congr 1;ring

variable (hv:BoundedLog V) (u:Cube n)
include hv
theorem product_ratio:
    Tendsto (fun t=>(twoTilts V u t-Z V u 0^2)/t^2)
      (𝓝[≠] 0) (𝓝 (connected V u*Z V u 0^2)):=by
  have d:HasDerivAt (oppositeStep V u) (2*(connected V u*Z V u 0^2)) 0:=by
    rw [←mul_assoc,centered_product hv];exact second_tilt hv u
  have a:=second_ratio (opposite_step hv u) d (by simp [oppositeStep];ring)
  simpa only [show twoTilts V u 0=Z V u 0^2 by simp [twoTilts,sq]] using a

end Source
end UV.HeatBulk
