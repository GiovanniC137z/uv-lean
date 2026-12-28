import UV.ZeroBoxDerivedCoordinates
import UV.ZeroBoxDerivedInsertion

/-! Simultaneous contact average. A single fraction cube is used
for the entire matrix word. The forward order of all factors,
including identity vertices and the hopping root, is preserved. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (r : Time)
  (q : L → V) (x : RootMomentum)

open Classical in
def link (a b : Multiset L) : Mat :=
  if spatial u a then gradedWilsonMark H.symbol (dirs u a.toList)
    (point (flux q b)) (fun j => point (q (coord a j))) x.2
  else 1

def atCell (a b : Multiset L) (t : L → ℝ) :=
  blockValue H m r.val (cell u (r,t) q a b) x

def atWord (l : Word L) (t : L → ℝ) :=
  concatenate H m r.val (layout u (r,t) q l) x

def integrated : Word L → Mat
  | [] => 1
  | a::l => H.inverse m r.val (x+drift q a l.sum) * link H u q x a l.sum * integrated l

theorem atCell_cont (a b : Multiset L) : Continuous (atCell H m u r q x a b) := by
  unfold atCell
  by_cases ha : spatial u a
  · simp only [blockValue,cell,if_pos ha,Block.vtx,frozen_value,symbol_eq]
    exact continuous_const.mul ((jet_cont _ _).comp (continuous_const.add
      (position_cont q r a b)))
  simp only [blockValue,cell,if_neg ha,Block.vtx]
  exact continuous_const

theorem atCell_congr {a : Multiset L} (b : Multiset L) {t v : L → ℝ}
    (he : ∀ i∈a,t i=v i) : atCell H m u r q x a b t=atCell H m u r q x a b v := by
  simp only [atCell,cell,position_congr q r b he]

theorem atWord_cons (a : Multiset L) (l : Word L) (t : L → ℝ) :
    atWord H m u r q x (a::l) t=atCell H m u r q x a l.sum t * atWord H m u r q x l t := rfl

theorem atWord_cont (l : Word L) : Continuous (atWord H m u r q x l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact (atCell_cont H m u r q x a l.sum).mul ih

theorem atWord_congr {l : Word L} {t v : L → ℝ}
    (h : ∀ i∈l.sum,t i=v i) : atWord H m u r q x l t=atWord H m u r q x l v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons] at h
    rw [atWord_cons,atWord_cons,atCell_congr H m u r q x l.sum
      (fun i hi => h i (Multiset.mem_add.mpr (.inl hi))),
      ih (fun i hi => h i (Multiset.mem_add.mpr (.inr hi)))]

variable [Fintype L]

theorem atCell_average {a : Multiset L} (ha : a.Nodup) (b : Multiset L) :
    (∫ t,atCell H m u r q x a b t ∂cube L) =
      H.inverse m r.val (x+drift q a b) * link H u q x a b := by
  by_cases h : spatial u a
  · simp only [atCell,blockValue,cell,if_pos h,Block.vtx,link]
    have hc : Continuous (fun t => (frozen u a (position (r,t) q a b)).value H.symbol () x.2) := by
      simp only [frozen_value,symbol_eq]
      exact (jet_cont _ _).comp (continuous_const.add (position_cont q r a b))
    rw [integral_const_mul_of_integrable (cube_integrable hc),single_average q r u H.symbol ha]
  simp [atCell,blockValue,cell,h,Block.vtx,link]

theorem word_average {l : Word L} (hn : l.sum.Nodup) :
    (∫ t,atWord H m u r q x l t ∂cube L)=integrated H m u r q x l := by
  classical
  induction l with
  | nil => simp [atWord,layout,concatenate,integrated]
  | cons a l ih =>
    rw [List.sum_cons,Multiset.nodup_add] at hn
    obtain ⟨ha,hb,hd⟩ := hn
    simp only [atWord_cons]
    have he := split_contacts (fun i => i∈a) (atCell_cont H m u r q x a l.sum)
      (atWord_cont H m u r q x l) (fun _ _ hh => atCell_congr H m u r q x _ hh)
      (fun _ _ hh => atWord_congr H m u r q x
        (fun i hi => hh i (Multiset.disjoint_left.mp hd.symm hi)))
    rw [he,atCell_average H m u r q x ha,ih hb,integrated]

theorem raw_average {l : Word L} (hn : l.sum.Nodup) :
    (∫ t,raw H m r.val u (r,t) q x l ∂cube L)=
      bill u r.val l • integrated H m u r q x l := by
  change (∫ t,bill u r.val l • atWord H m u r q x l t ∂cube L)=_
  rw [integral_smul,word_average H m u r q x hn]

end UV.BoxLimit.Source
