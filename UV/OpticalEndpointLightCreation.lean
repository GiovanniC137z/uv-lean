import UV.OpticalEndpointLightSlot
import UV.OpticalEndpointLightJacobi

/-! The action of the number-basis ladder operators on literal single-level tests. The amplitude at the missing negative level vanishes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def one (i:ℕ) (v:Z):Ladder Z:=lp.single 2 i v
omit [InnerProductSpace ℂ Z] in
theorem one_at (i n:ℕ) (v:Z):one i v n=if n=i then v else 0:=by
  by_cases h:n=i
  · subst n
    exact (lp.single_apply_self ..).trans (if_pos rfl).symm
  exact (lp.single_apply_ne _ _ _ h).trans (if_neg h).symm

theorem single_raise (i:ℕ) (x:V):
    M.raise (M.slot i x)=one (i+1) ((amp (i+1):ℂ) • M.J x):=by
  refine lp.ext <| funext fun n=>?_
  change inc (M.base (M.slot i x)) n=_
  rw [M.slot_base,one_at]
  change inc (one i (M.J x)) n=_
  by_cases h:n=0
  · subst n;rw [inc_zero,if_neg (by omega)]
  rw [inc,one_at];split_ifs with a b c
  · rw [show n=i+1 by omega]
  · omega
  · omega
  exact smul_zero _

theorem single_lower (i:ℕ) (x:V):
    M.lower (M.slot i x)=one (i-1) ((amp i:ℂ) • M.J x):=by
  refine lp.ext <| funext fun n=>?_
  change dec (M.base (M.slot i x)) n=_
  rw [M.slot_base,one_at]
  change dec (one i (M.J x)) n=_
  rw [dec,one_at]
  by_cases h:i=0
  · subst i;simp [amp]
  split_ifs with a b c
  · rw [a]
  · omega
  · omega
  exact smul_zero _

theorem lift_one (A:Z→L[ℂ]Z) (i:ℕ) (v:Z):liftOp A (one i v)=one i (A v):=by
  refine lp.ext <| funext fun n=>?_
  rw [image_at,one_at,one_at];split <;> simp

end Mode

end UV.RadialLight
