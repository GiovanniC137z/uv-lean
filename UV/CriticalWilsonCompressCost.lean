import UV.CriticalWilsonCompression

/-! Finite-column compression remains quantitative throughout the unit Hilbert–Schmidt ball. The additive error retains the same bound even for empty projections. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane
variable {I:Type} [DecidableEq I]
open UV.HeatLinkDeterminant

omit [DecidableEq I] in
theorem loss_nn (a:HSKernel I):0≤loss a:=by
  apply tsum_nonneg
  intro i
  have m:=mass_nn a i
  exact (div_nonneg (sq_nonneg _) (by positivity)).trans (deficit_bounds m).1

theorem low_square (a:HSKernel I) (s:Finset I):
    low a s ^ 2 ≤ 2*((s.card:ℝ)+‖a‖^2)*loss a:=by
  have h:0≤low a s:=Finset.sum_nonneg (fun j _=>mass_nn a j)
  have l:=loss_nn a
  rcases h.eq_or_lt with h|h
  · rw [←h,show (0:ℝ)^2=0 by norm_num];positivity
  apply ((div_le_iff₀' (by positivity)).mp (compress a s)).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [low_cap a s]) l

theorem budget (a b:HSKernel I) (s:Finset I) {T K R:ℝ}
    (ha:‖a-b‖≤1) (hT:0<T) (h:T≤low a s+K) (u:(s.card:ℝ)+‖a‖^2≤R) :
    T^2 ≤ (64*R+32+2*(2+K)^2)*(1+loss b):=by
  have w:=loss_nn b
  have d:‖b‖^2≤2*‖a‖^2+2:=by
    have l:=norm_le_norm_sub_add b a
    rw [norm_sub_rev] at l
    nlinarith only [pow_le_pow_left₀ (norm_nonneg b)
      (l.trans (add_le_add_right ha _)) 2,sq_nonneg (‖a‖-1)]
  have l:T≤2*low b s+(2+K):=by
    nlinarith only [cost_near a b s,h,pow_le_pow_left₀ (norm_nonneg _) ha 2]
  have v:T^2≤8*low b s^2+2*(2+K)^2:=by
    nlinarith only [pow_le_pow_left₀ hT.le l 2,sq_nonneg (2*low b s-(2+K))]
  have z:16*((s.card:ℝ)+‖b‖^2)≤64*R+32:=by
    linarith only [u,d,Nat.cast_nonneg (α:=ℝ) s.card,sq_nonneg ‖a‖]
  have r:0≤R:=le_trans (by positivity) u
  linarith only [v,low_square b s,mul_le_mul_of_nonneg_right z w,
    mul_nonneg (sq_nonneg (2+K)) w,r]


end UV.CriticalWilson
