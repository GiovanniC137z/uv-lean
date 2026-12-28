import UV.PairDiracRepairBare

/-! The graph alphabet consists of the kinetic square, a marked pair, the background pair inserted by the resolvent, and a final endpoint. No analytic graph hypothesis is part of the data. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

inductive Event (X : Type) [MeasurableSpace X] where
  | diagonal {i j : ℕ} (b : Route X) (l : Chord X i) (d : Chord X j) (hn : 0 < i+j)
  | pair {i : ℕ} (b : Route X) (l : Chord X i)
  | unmarked (b : Offset X)
  | endpoint

variable {X : Type} [MeasurableSpace X] (M : Model) (a : ℝ)

namespace Event

def value : Event X → X → Site → ℝ → Spin
  | .diagonal b l d _ => onVertex M a b l d
  | .pair b l => offVertex M a b l
  | .unmarked b => bare M b
  | .endpoint => fun _ _ _ => 1

def price : Event X → X → ℝ
  | .diagonal _ l d _ => fun x => bill a l x*bill a d x
  | .pair _ l => bill a l
  | .unmarked _ | .endpoint => fun _ => 1

def hop : Event X → Prop
  | .diagonal .. | .endpoint => False
  | .pair .. | .unmarked _ => True

theorem price_nonneg (e : Event X) (x : X) : 0 ≤ e.price a x := by
  cases e with
  | diagonal b l d h => exact mul_nonneg (bill_pos a l x).le (bill_pos a d x).le
  | pair b l => exact (bill_pos a l x).le
  | unmarked | endpoint => exact zero_le_one

variable {a} {T : ℝ}
theorem realize (ht : 0≤T) (ha : 0<a) (e : Event X) :
    ∃ (v : Vertex X T) (B : ℝ), v.val=e.value M a ∧ 0≤B ∧
      BoundedSite v (fun x => B*e.price a x) ∧
      (e.hop → SummedSite v (fun x => B*e.price a x)) := by
  cases e with
  | diagonal b l d h =>
    obtain ⟨v,B,hv,hB,hb⟩ := on_certificate M b ht ha l d h
    exact ⟨v,B,hv,hB,hb,fun h => False.elim h⟩
  | pair b l =>
    obtain ⟨v,B,hv,hB,hb⟩ := off_certificate M b ht ha l
    exact ⟨v,B,hv,hB,hb.bounded,fun _ => hb⟩
  | unmarked b =>
    refine ⟨bareVertex M T b,bareCost M,rfl,tsum_nonneg (fun _ => norm_nonneg _),?_⟩
    simp only [price,mul_one]
    exact ⟨(bare_sum M b).bounded,fun _ => bare_sum M b⟩
  | endpoint =>
    refine ⟨lastVertex X T,1,rfl,zero_le_one,?_,fun h => False.elim h⟩
    simp only [price,mul_one]
    exact last_bound X T

end Event

end UV.FixedShell
