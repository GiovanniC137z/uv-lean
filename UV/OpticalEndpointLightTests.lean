import UV.OpticalEndpointLightRegular

/-! On regular vectors, both ladder operations land back in the quadratic form domain. This permits the two weak commutators on every pair of energy eigenvectors. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

variable {x:M.D}
def rise (h:M.Regular x):M.D:=by
  have s:Summable fun i=>‖inc x.val i‖^2:=by
    rw [←summable_nat_add_iff 1]
    simpa only [inc,amp_size,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using h.1
  let y:Ladder V:=⟨_,seq_of_sum _ s⟩
  refine ⟨y,?_⟩
  change Summable (fun n:ℕ=>(n:ℝ)*‖M.J (inc x.val n)‖^2)
  rw [←summable_nat_add_iff 1]
  refine h.2.congr fun i=>?_
  rw [inc,map_smul,amp_size,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,base_at]
  ring

def fall (h:M.Regular x):M.D:=by
  have s:Summable fun i=>‖dec x.val i‖^2:=by
    have a:Summable (fun n:ℕ=>(n:ℝ)*‖x.val n‖^2):=
      h.1.of_nonneg_of_le (fun _=>by positivity) (fun i=>mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
    simpa only [dec,amp_size] using (summable_nat_add_iff 1).mpr a
  let y:Ladder V:=⟨_,seq_of_sum _ s⟩
  refine ⟨y,?_⟩
  change Summable (fun n:ℕ=>(n:ℝ)*‖M.J (dec x.val n)‖^2)
  refine ((summable_nat_add_iff 1).mpr h.2).of_nonneg_of_le (fun _=>by positivity) fun i=>?_
  rw [dec,map_smul,amp_size,Nat.cast_add,Nat.cast_one,base_at,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α:=ℝ) i)]) (sq_nonneg _)

variable (h:M.Regular x)
theorem rise_val (i:ℕ):(M.rise h).val i=inc x.val i:=rfl
theorem fall_val (i:ℕ):(M.fall h).val i=dec x.val i:=rfl
theorem rise_base:M.base (M.rise h)=M.raise x:=by
  refine lp.ext <| funext fun i=>?_
  rw [M.base_at,rise_val,inc,map_smul];rfl
theorem fall_base:M.base (M.fall h)=M.lower x:=by
  refine lp.ext <| funext fun i=>?_
  rw [M.base_at,fall_val,dec,map_smul];rfl

end Mode

end UV.RadialLight
