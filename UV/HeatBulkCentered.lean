import UV.HeatBulkBill

/-! Variation of the susceptibility after subtracting the tested log second difference in the full normalized law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

def net (V:Cube n→ℝ) (u:Cube n) (c t:ℝ):=
  quotient (changedMass V u c) (Z V u 0) t - bill V u t/t^2

variable (h:Curvature V δ) (hv:BoundedLog V) (u:Cube n)
include h hv
theorem net_limit (c:ℝ):
    Tendsto (net V u c) (𝓝[≠] 0) (𝓝 (c*Z V u 0)):=by
  have g:Tendsto (fun t:ℝ=>t^2) (𝓝[≠] 0) (𝓝 0):=by
    simpa using ((show Tendsto (fun x:ℝ=>x) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).pow 2)
  have k:=g.const_mul (ceiling δ (quad u) c)
  rw [mul_zero] at k
  have r:=g.const_mul (2*ceiling δ (quad u) c^2*Z V u 0)
  rw [mul_zero] at r
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _=>dist_nonneg) ?_ r
  filter_upwards [self_mem_nhdsWithin,k.eventually (gt_mem_nhds zero_lt_one)] with t z p
  rw [Real.dist_eq,net,sub_sub]
  exact bill_bound h hv u c t z p.le

theorem root_between (d:0≤δ) (e:δ≤1/8) (t:ℝ):
    net V u (quad u) t≤quotient (root V u) (Z V u 0) t-bill V u t/t^2 ∧
    quotient (root V u) (Z V u 0) t-bill V u t/t^2≤net V u (quad u*(1+24*δ^2)) t:=by
  have a:changedMass V u (quad u) t≤root V u t:=
    le_of_sq_le_sq ((lower hv u t).trans_eq (root_sq hv u t).symm) (sqrt_nonneg _)
  have b:root V u t≤changedMass V u (quad u*(1+24*δ^2)) t:=
    le_of_sq_le_sq ((root_sq hv u t).trans_le (upper hv u t d e h)) (Z_pos (changed_bound hv u _ _) u _).le
  unfold net quotient
  constructor <;>gcongr

end Source
end UV.HeatBulk
