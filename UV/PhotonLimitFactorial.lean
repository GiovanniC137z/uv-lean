import UV.PhotonLimitFalling

/-! The error of the factorial approximation goes to zero at fixed moment order. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


theorem estimate (r:ℕ) {n i:ℕ} (p:0<n) (b:i≤n):
    dist (((i:ℝ)/n)^r) ((i.descFactorial r:ℝ)/(n:ℝ)^r) ≤(r:ℝ)^2/n:=by
  rw [Real.dist_eq,div_pow,←sub_div,abs_of_nonneg (div_nonneg
    (sub_nonneg.mpr (by exact_mod_cast Nat.descFactorial_le_pow i r)) (by positivity))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact imbalance r b

theorem small (r:ℕ):Tendsto (fun n:ℕ=>(r:ℝ)^2/n) atTop (𝓝 0):=by
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem diagonal (r:ℕ):
    Tendsto (fun n:ℕ=>(n.descFactorial r:ℝ)/(n:ℝ)^r) atTop (𝓝 1):=by
  refine Metric.tendsto_nhds.mpr fun ε p=>?_
  filter_upwards [eventually_gt_atTop 0,(small r).eventually (gt_mem_nhds p)] with n b u
  rw [dist_comm]
  simpa only [div_self (by positivity:(n:ℝ)≠0),one_pow] using (estimate r b le_rfl).trans_lt u

end Spectral
end UV.PhotonLimit
