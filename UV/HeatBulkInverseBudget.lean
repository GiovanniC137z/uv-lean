import UV.HeatBulkSimultaneous
import UV.ZeroKuboBudget

/-! A single marked cost on a link gives a first-order and a second-order resolvent budget. The formula retains the diagonal identity in each inverse. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open Matrix FiniteHop
variable {I:Type}
variable [Fintype I] {P K L U:Table I}


def reserveTable (P K:Table I):=P+limitTable P K K
theorem limit_nonneg (p:NN P) (k:NN K) (u:NN U):NN (limitTable P K U):=by
  have m:=(p.mul k).mul p
  have q:=((m.mul u).mul p).add ((p.mul u).mul m)
  exact (((p.mul u).mul p).add q).add q

theorem singles (p:NN P) (k:NN K) (u:NN U) (i j:I):
    (P*U*P) i j≤limitTable P K U i j:=by
  have m:=(p.mul k).mul p
  have q:=((m.mul u).mul p).add ((p.mul u).mul m)
  exact le_trans (le_add_of_nonneg_right (q i j)) (le_add_of_nonneg_right (q i j))

theorem reserve (p:NN P) (k:NN K) (i j:I):
    P i j≤reserveTable P K i j ∧ (P*K*P) i j≤reserveTable P K i j:=
  ⟨le_add_of_nonneg_right (limit_nonneg p k k i j),
    (singles p k k i j).trans (le_add_of_nonneg_left (p i j))⟩

theorem random_inverse {X:Ω→Table I} (p:NN P) (a:Incurs μ K X):
    Incurs μ (reserveTable P K) (fun x=>limitTable P K (X x)):=by
  have m:=(p.mul a.base).mul p
  have r:=((a.left m).right p).add ((a.left p).right m)
  have h:Incurs μ (limitTable P K K) (fun x=>limitTable P K (X x)):=
    ((((a.left p).right p).add r).add r)
  exact h.grow fun i j=>le_add_of_nonneg_left (p i j)

theorem scalar_table (c:ℝ):
    limitTable P K (c • U)=c • limitTable P K U:=by
  simp only [limitTable,Matrix.mul_smul,smul_mul_assoc,smul_add]

end Fluctuation
end UV.HeatBulk
