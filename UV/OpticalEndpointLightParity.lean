import UV.OpticalEndpointLightCarrier
import UV.OpticalEndpointLightTerms

/-! Projection onto odd occupation of the selected transverse mode preserves the full magnetic form domain. Even and odd configurations do not mix. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def odd (x:M.D):M.D:=by
  let y:Ladder V:=⟨fun i=>if i%2=1 then x.val i else 0,seq_of_sum _ <|
    (squares x.val).summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun n=>by
      split
      · exact le_rfl
      rw [norm_zero,zero_pow (by decide:(2:ℕ)≠0)];positivity)⟩
  refine ⟨y,(M.occupation x).of_nonneg_of_le
    (fun n=>mul_nonneg (Nat.cast_nonneg _) (sq_nonneg ‖M.J (y n)‖)) fun i=>?_⟩
  change (i:ℝ)*‖M.J (if i%2=1 then x.val i else 0)‖^2≤_
  split
  · exact le_rfl
  rw [map_zero,norm_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero];positivity

theorem odd_val (x:M.D) (n:ℕ):(M.odd x).val n=if n%2=1 then x.val n else 0:=rfl
theorem odd_base (x:M.D) (n:ℕ):M.base (M.odd x) n=if n%2=1 then M.base x n else 0:=by
  rw [M.base_at,M.odd_val];split <;> simp only [M.base_at,map_zero]

theorem odd_lower (x:M.D) (n:ℕ):M.lower (M.odd x) n=if n%2=0 then M.lower x n else 0:=by
  change dec (M.base (M.odd x)) n=if _ then dec (M.base x) n else _
  rw [dec,M.odd_base,dec]
  split_ifs <;> first | rfl | exact smul_zero _ | omega
theorem odd_up (x:M.D) (n:ℕ):M.raise (M.odd x) n=if n%2=0 then M.raise x n else 0:=by
  change inc (M.base (M.odd x)) n=if _ then inc (M.base x) n else _
  by_cases h:n=0
  · subst n;simp only [inc_zero,ite_self]
  rw [inc,M.odd_base,inc]
  split_ifs <;> first | rfl | exact smul_zero _ | omega
theorem odd_mark (x:M.D) (n:ℕ):M.mark (M.odd x) n=if n%2=0 then M.mark x n else 0:=by
  change M.field (M.raise (M.odd x) n-M.lower (M.odd x) n)=if _ then
    M.field (M.raise x n-M.lower x n) else _
  rw [odd_lower,odd_up];split <;> simp

end Mode

end UV.RadialLight
