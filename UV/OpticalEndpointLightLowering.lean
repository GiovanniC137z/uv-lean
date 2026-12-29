import UV.OpticalEndpointLightDescend
import UV.OpticalEndpointLightDiscrete

/-! A full-quantum comparison with the one-sided shift. The second-neighbor exchange leaves two nonnegative boundary coefficients and no contribution at infinity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

theorem row_price (x:M.D) (n:ℕ):
    M.term (M.descend x) n+M.k*‖M.base x (n+1)‖^2+M.remainder x n≤
      M.term x (n+1)+M.remainder x (n+2):=by
  have w:=exchange_price n (le_trans (le_abs_self _) (M.cross_cost x (n+1)))
  have y:((n:ℝ)+2)/((n:ℝ)+1)=2-(n:ℝ)/((n:ℝ)+1):=by field_simp;ring
  rw [y] at w
  have r:M.remainder x (n+2)=((n:ℝ)+2)/((n:ℝ)+3)*‖M.F x (n+1+2)‖^2:=by
    simp only [remainder,Nat.cast_add,Nat.cast_ofNat,show (n:ℝ)+2+1=(n:ℝ)+3 by ring]
  rw [r,remainder,term,term,diag,diag,cross,cross,Nat.cast_add,Nat.cast_one]
  change ‖x.val (n+1)‖^2+M.k*((n:ℝ)*‖M.base x (n+1)‖^2)+(2*(n:ℝ)+1)*‖M.F x (n+1)‖^2-
    2*(link n*⟪M.F x (n+1),M.F x (n+1+2)⟫.re)+_+_≤_
  linarith only [w]

theorem shift_comparison (x:M.D) (o:x.val 0=0):
    ‖M.into (M.descend x)‖^2+M.k*‖M.base x‖^2≤‖M.into x‖^2:=by
  have z:M.term x 0=0:=by
    simp [term,diag,cross,F,M.base_at,o]
  have a:=(hasSum_nat_add_iff' 1).mpr (M.accounting x)
  rw [Finset.range_one,Finset.sum_singleton,z,sub_zero] at a
  have b:=(hasSum_nat_add_iff' 1).mpr (squares (M.base x))
  rw [Finset.range_one,Finset.sum_singleton,M.base_at,o,map_zero,norm_zero,
    zero_pow (by decide:(2:ℕ)≠0),sub_zero] at b
  have r:=(M.rem_s x).hasSum
  have l:=hasSum_le (M.row_price x) (((M.accounting (M.descend x)).add (b.mul_left _)).add r)
    (a.add ((hasSum_nat_add_iff' 2).mpr r))
  linarith only [l,Finset.sum_nonneg (s:=Finset.range 2) fun i _=>M.rem_nn x i]

end Mode

end UV.RadialLight
