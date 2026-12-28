import UV.ZeroBoxDerivedDouble
import UV.ZeroBoxDerivedIntertwine

/-! The full insertion rule on a routed word. The two terms on
the current block and the translated prefix of the recursive term
are derived from a single marked variation of the original word. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m r : ℝ) (u : Kind L) (s : Aux L)
  (q : L → V) (x : RootMomentum) (i : L)

def raw (l : Word L) : Mat :=
  bill u r l • concatenate H m r (layout u s q l) x

theorem raw_cons (a : Multiset L) (l : Word L) :
    raw H m r u s q x (a::l) =
      (factor u r a l • blockValue H m r (cell u s q a l.sum) x) * raw H m r u s q x l := by
  simp only [raw,bill,layout,concatenate,List.map_cons,List.prod_cons,
    smul_mul_assoc,mul_smul_comm,←mul_smul,mul_comm (factor u r a l) (bill u r l)]

theorem mark_before (a : Multiset L) (l : Word L) (h : l≠[] → Valid l l.sum) :
    mark i (before a (raw H m r u s q x)) l =
      (factor u r a l • blockValue H m r (cell u s q a l.sum) (pushMode (q i) x)) *
        mark i (raw H m r u s q x) l := by
  by_cases he : l=[]
  · subst l;simp [mark]
  let M := factor u r a l • blockValue H m r (cell u s q a l.sum) (pushMode (q i) x)
  symm
  refine mark_map (h he) i (act M) _ _ ?_
  intro k hk
  have hf : factor u r a k=factor u r a l := by simp [factor,hk.ne,he]
  rw [before,raw_cons,hf,hk.mass,shifted_block]
  rfl

theorem mark_cell (a : Multiset L) (l : Word L)
    (ha : l≠[] → a≠0) (h : l≠[] → Valid l l.sum) :
    mark i (raw H m r u s q x) (a::l) =
      (factor u r a l • oneSeat H m r (q i) (cell u s q a l.sum) x (paint u s i)) *
        raw H m r u s q x l +
      (factor u r a l • blockValue H m r (cell u s q a l.sum) (pushMode (q i) x)) *
        mark i (raw H m r u s q x) l := by
  rw [mark,mark_before H m r u s q x i a l h,
    raw_cons H m r u s q x {i},←neg_mul,inverse_slot H m r u s q x i _ (by simp),
    raw_cons H m r u s q x (i ::ₘ a),vertex_slot H m r u s q x i a l ha,
    raw_cons H m r u s q x a,seat_sum,List.sum_cons]
  simp only [cell,drift,←mul_assoc,mul_smul_comm,smul_add,add_mul]

theorem word_seats {l : Word L} {b} (h : Valid l b) :
    mark i (raw H m r u s q x) l =
      bill u r l • allSeats H m r (paint u s i) (q i) (layout u s q l) x := by
  induction l generalizing b with
  | nil => simp [layout,mark,allSeats]
  | cons a l ih =>
    have hd : mark i (raw H m r u s q x) l =
        bill u r l • allSeats H m r (paint u s i) (q i) (layout u s q l) x := by
      by_cases hl : l=[]
      · subst l;simp [layout,mark,allSeats]
      exact ih (h.tail.2 hl)
    rw [mark_cell H m r u s q x i a l h.tail.1 h.tail.2,hd,raw,bill,layout,allSeats]
    simp only [smul_mul_assoc,mul_smul_comm,smul_add,←mul_smul,mul_comm (factor u r a l) (bill u r l)]

end UV.BoxLimit.Source
