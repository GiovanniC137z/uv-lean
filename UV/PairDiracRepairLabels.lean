import UV.PairDiracRepairLoop
import UV.PairDiracRepairPath
import UV.PairDiracRepairDressing

/-! Count all the physical ends, including several insertions at a single kinetic contact and every leftover endpoint phase. Only a permutation is allowed between these ends and the Wick pairs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {X : Type} [MeasurableSpace X] {n : ℕ}

def cost (a : ℝ) (l : List (Leg X)) (x : X) :=
  (l.map (fun d => endPrice a d x)).prod

theorem cost_append (a : ℝ) (l d : List (Leg X)) (x : X) :
    cost a (l++d) x = cost a l x * cost a d x := by
  rw [cost,List.map_append,List.prod_append]; rfl

theorem cost_join (a : ℝ) (L : List (List (Leg X))) (x : X) :
    cost a L.flatten x = (L.map (fun l => cost a l x)).prod := by
  induction L with
  | nil => rfl
  | cons l L ih => rw [List.flatten_cons,cost_append,ih,List.map_cons,List.prod_cons]

theorem chord_cost (a : ℝ) (l : Chord X n) (x : X) :
    cost a (List.ofFn l) x = bill a l x := by
  rw [cost,List.map_ofFn,Fin.prod_ofFn]; rfl

def labels : Event X → List (Leg X)
  | .diagonal _ l d _ => List.ofFn l ++ List.ofFn d
  | .pair _ l => List.ofFn l
  | .unmarked _ | .endpoint => []

theorem label_cost (a : ℝ) (e : Event X) (x : X) : cost a (labels e) x = e.price a x := by
  cases e with
  | diagonal => rw [labels,cost_append,chord_cost,chord_cost,Event.price]
  | pair => rw [labels,chord_cost,Event.price]
  | unmarked | endpoint => rfl

def chainEnds (D : Fin n → Reading X) :=
  (List.ofFn (fun i => labels (D i).event)).flatten

theorem chain_cost (p : Parameters) (D : Fin n → Reading X) (x : X) :
    cost p.a (chainEnds D) x = pathPrice p D x := by
  rw [chainEnds,cost_join,List.map_ofFn,Fin.prod_ofFn,pathPrice]
  exact Finset.prod_congr rfl fun i _ => label_cost p.a (D i).event x

def loopEnds (n : ℕ) (D : ℕ → Reading X) :=
  chainEnds (fun i : Fin (n+2) => D i.val)

theorem loop_cost (p : Parameters) (n : ℕ) (D : ℕ → Reading X) (x : X) :
    cost p.a (loopEnds n D) x = loopPrice p n D x := by
  rw [loopEnds,chain_cost,pathPrice,loopPrice]
  exact Fin.prod_univ_eq_prod_range (fun i => (D i).event.price p.a x) (n+2)

theorem cost_perm (a : ℝ) {l d : List (Leg X)} (h : l.Perm d) (x : X) :
    cost a l x = cost a d x := (h.map _).prod_eq

end UV.FixedShell
