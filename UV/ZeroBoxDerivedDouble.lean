import UV.ZeroBoxDerivedShift

/-! The two product-rule terms at one seat. A new inverse insertion
has the minus sign of differentiation of an inverse. A new mark
on an existing Wilson contact has the original interpolation weight.
The temporal pencil has no higher contacts. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator SchwartzMap
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m r : ℝ) (u : Kind L) (s : Aux L)
  (q : L → V) (x : RootMomentum)

def inverseHit (p : V) (b : RootMomentum) (x : RootMomentum) : Mark → Mat
  | .time => H.inverse m r (pushMode p x+b)
  | .space k t => H.inverse m r (pushMode p x+b) *
      (H.negativeSymbolDerivative (0,(axis k).val)).eval r (x+b+(0,t • point p))

def vertexHit (p : V) (b : Block) (x : RootMomentum) : Mark → Mat
  | .time => 0
  | .space k t =>
      H.inverse m r (pushMode p x+b.shift) * b.fresh H (axis k) (x.2+t • point p)

theorem seat_sum (p : V) (b : Block) (a : Mark) :
    oneSeat H m r p b x a =
      inverseHit H m r p b.shift x a * blockValue H m r b x+vertexHit H m r p b x a := by
  cases a <;> simp only [inverseHit,vertexHit,oneSeat,blockValue,add_zero,mul_assoc]

theorem inverse_space {i : L} {k : Fin 3} (hi : u i=some k) (b : Multiset L) :
    (H.negativeSymbolDerivative (0,(axis k).val)).eval r
        (x+orderedPhotonChart (flux q b)+(0,fraction (s.2 i) • point (q i))) =
      -(r:ℂ) • (cell u s q {i} b).vtx H x.2 := by
  have ha : spatial u {i} := by simp [spatial,hi]
  simp only [cell,if_pos ha,Block.vtx,frozen_value,single_symbol,
    singleton_position,RootedHopping.negativeSymbolDerivative,RootedInsertion.eval,
    Complex.ofReal_zero,mul_zero,zero_smul,neg_zero,zero_add,
    SchwartzMap.neg_apply,SchwartzMap.pderivCLM_apply,Prod.snd_add,
    smul_neg,neg_smul,dir,vec,hi,Option.getD_some]

theorem inverse_slot (i : L) (l : Word L) (hl : l≠[]) :
    -(factor u r {i} l • blockValue H m r (cell u s q {i} l.sum) x) =
      inverseHit H m r (q i) (orderedPhotonChart (flux q l.sum)) x (paint u s i) := by
  rw [factor_one u r i hl,blockValue,single_cell]
  cases hi : u i with
  | none =>
    have ha : ¬spatial u {i} := by simp [spatial,hi]
    simp [paint,hi,inverseHit,cell,ha,Block.vtx]
  | some k =>
    simp only [paint,hi,reduceCtorEq,if_false,inverseHit,inverse_space H r u s q x hi,
      neg_smul,mul_neg,mul_smul_comm]

theorem vertex_slot (i : L) (a : Multiset L) (l : Word L) (ha : l≠[] → a≠0) :
    factor u r (i ::ₘ a) l • blockValue H m r (cell u s q (i ::ₘ a) l.sum) x =
      factor u r a l • vertexHit H m r (q i) (cell u s q a l.sum) x (paint u s i) := by
  cases hi : u i with
  | none => simp [no_double_time u r hi ha,paint,hi,vertexHit]
  | some k =>
    have hn : u i≠none := by simp [hi]
    rw [factor_space u r hn,blockValue,shifted_inverse]
    by_cases he : spatial u a
    · rw [if_pos he,head_spatial H u s q x a l.sum i hn he]
      simp only [paint,hi,vertexHit,dir,Option.getD_some]
    rw [if_neg he]
    simp only [zero_smul,paint,hi,vertexHit,head_temporal H u s q _ _ he,
      mul_zero,smul_zero]

end UV.BoxLimit.Source
