import UV.OpticalEndpointLightTerms

/-! The unilateral shift preserves the full form domain. The scalar remainder used in the magnetic comparison is summable. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def descend (x:M.D):M.D:=by
  let y:Ladder V:=⟨fun n=>x.val (n+1),seq_of_sum _ ((summable_nat_add_iff 1).mpr (squares x.val).summable)⟩
  refine ⟨y,((summable_nat_add_iff 1).mpr (M.occupation x)).of_nonneg_of_le
    (fun i=>mul_nonneg (Nat.cast_nonneg i) (sq_nonneg _)) ?_⟩
  intro n
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (sq_nonneg _)

theorem norm_shift (x:M.D) (o:x.val 0=0):‖M.base (M.descend x)‖^2=‖M.base x‖^2:=by
  have k:=(hasSum_nat_add_iff' 1).mpr (squares (M.base x))
  rw [Finset.range_one,Finset.sum_singleton,M.base_at,o,map_zero,norm_zero,
    zero_pow (by decide:(2:ℕ)≠0),sub_zero] at k
  exact (squares (M.base (M.descend x))).unique k

def remainder (x:M.D) (n:ℕ):=(n:ℝ)/((n:ℝ)+1)*‖M.F x (n+1)‖^2
theorem rem_nn (x:M.D) (n:ℕ):0≤M.remainder x n:=by unfold remainder;positivity
theorem rem_s (x:M.D):Summable (M.remainder x):=by
  have s:Summable (fun n=>‖M.F x n‖^2):=(squares (liftOp M.field (M.base x))).summable
  refine ((summable_nat_add_iff 1).mpr s).of_nonneg_of_le (M.rem_nn x) ?_
  exact fun n=>mul_le_of_le_one_left (sq_nonneg _) (div_le_one_of_le₀ (by linarith) (by positivity))

end Mode

end UV.RadialLight
