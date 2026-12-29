import UV.OpticalEndpointFormAscoli

/-! A bounded radial kinetic form controls a compact embedding for one scalar channel, for every smooth density comparable to r⁴. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band


open BoundedContinuousFunction

theorem compare_distance (d:Chart) (x y:C ℂ):
    dist (rad d x) (rad d y)≤√(dr.real univ*(d.hi*(dist (curve x) (curve y))^2)):=by
  rw [dist_eq_norm,←map_sub]
  apply le_sqrt_of_sq_le
  rw [rad,Chart.mass,←smul_eq_mul,←integral_const]
  refine integral_mono_ae (d.mass_int _ _) (integrable_const _) ?_
  filter_upwards [radial_ae] with r h
  have u:=dist_coe_le_dist (f:=curve x) (g:=curve y) (⟨r,Ioo_subset_Icc_self h⟩:Edge)
  change dist (r^2 • wave scalar x r) (r^2 • wave scalar y r)≤_ at u
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at u
  rw [show wave scalar (x-y) r=wave scalar x r-wave scalar y r from by simp [wave]]
  apply (mul_le_mul_of_nonneg_right (d.upper _ h) (sq_nonneg _)).trans
  rw [mul_assoc,show r^4=(r^2)^2 from by ring,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 2) d.hp.le

theorem rellich (d:Chart) (x:ℕ→C ℂ) (B:ℝ) (b:∀ i,(d.kinetic scalar (x i) (x i)).re≤B):
    ∃ k:ℕ→ℕ,StrictMono k ∧ CauchySeq (fun i=>rad d (x (k i))):=by
  obtain ⟨l,m,u⟩:=precompact x (6*B/d.lo) fun i=>by
    rw [le_div_iff₀ d.lp,mul_comm]
    exact (velocity_price d (x i)).trans (mul_le_mul_of_nonneg_left (b i) (by norm_num))
  refine ⟨l,m,?_⟩
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at *
  have w:=(((u.pow 2).const_mul d.hi).const_mul (dr.real univ)).sqrt
  simp only [zero_pow (show (2:ℕ)≠0 by decide),mul_zero,sqrt_zero] at w
  exact squeeze_zero (fun _=>dist_nonneg) (fun _=>compare_distance d _ _) w

end Lowest

end UV.WilsonForm
