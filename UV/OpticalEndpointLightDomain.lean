import UV.OpticalEndpointLightModes

/-! The free form domain is the square-summable sequence of rest-form vectors with finite number expectation for this oscillator. Both ladder operations are defined without a photon cutoff. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def space:Submodule ℂ (Ladder V) where
  carrier:={x|Summable fun n:ℕ=>(n:ℝ)*‖M.J (x n)‖^2}
  zero_mem':=by simp;exact summable_zero
  add_mem':=by
    intro x y hx hy
    change Summable _ at hx hy ⊢
    refine ((hx.add hy).mul_left 2).of_nonneg_of_le (fun _=>by positivity) fun n=>?_
    simp only [lp.coeFn_add,Pi.add_apply,map_add]
    rw [←mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [WilsonForm.Lowest.twice (M.J (x n)) (M.J (y n)),
        sq_nonneg ‖M.J (x n)-M.J (y n)‖]) (Nat.cast_nonneg _)
  smul_mem':=by
    intro c x hx
    change Summable _ at hx ⊢
    refine (hx.mul_left (‖c‖^2)).congr fun n=>?_
    simp only [lp.coeFn_smul,Pi.smul_apply,map_smul,norm_smul,mul_pow]
    ring
abbrev D:=↥M.space
def base:M.D→ₗ[ℂ]Ladder Z:=(liftOp M.J).comp M.space.subtype
theorem base_at (x:M.D) (n:ℕ):M.base x n=M.J (x.val n):=rfl
theorem base_one:Function.Injective M.base:=by
  intro x y h
  exact Subtype.ext (lp.ext (funext fun i=>M.inj (congrArg (fun u:Ladder Z=>u i) h)))
theorem base_le (x:M.D):‖M.base x‖≤‖x.val‖:=energy_le fun _=>M.bound _
theorem occupation (x:M.D):Summable (fun n:ℕ=>(n:ℝ)*‖M.base x n‖^2):=x.property

theorem dec_sq (x:M.D):HasSum (fun n=>‖dec (M.base x) n‖^2)
    (∑' n:ℕ,(n:ℝ)*‖M.base x n‖^2):=by
  simpa only [dec,amp_size,Finset.range_one,Finset.sum_singleton,Nat.cast_zero,
    zero_mul,sub_zero] using (hasSum_nat_add_iff' 1).mpr (M.occupation x).hasSum

theorem inc_sq (x:M.D):HasSum (fun n=>‖inc (M.base x) n‖^2)
    ((∑' n:ℕ,(n:ℝ)*‖M.base x n‖^2)+‖M.base x‖^2):=by
  rw [←hasSum_nat_add_iff' 1,Finset.range_one,Finset.sum_singleton,inc_zero,norm_zero,
    zero_pow (by decide:(2:ℕ)≠0),sub_zero]
  simpa only [inc,amp_size,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
    (M.occupation x).hasSum.add (squares (M.base x))

end Mode

end UV.RadialLight
