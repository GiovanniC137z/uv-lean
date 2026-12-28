import UV.ZeroKuboRooted
import UV.ZeroKuboRecover

/-! An unexpanded real-charge estimate for every positive mass. All meshes and common shifts have disappeared from the statement. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open FiniteHop
variable {R a m U : ℝ} {hr : 0<R} {F B G H : Connection (frame hr)}

def fullConstant (a : ℝ) (hm : 0<m) := 4*rate (chooseRates a hm)*budgetConstant a hm
theorem full_nn (a : ℝ) (hm : 0<m) : 0≤fullConstant a hm :=
  mul_nonneg (mul_nonneg (by norm_num) (rate_nonneg _)) (budget_nn hm a)

theorem exact_second_difference (hR : 1≤R) (ha : 0<a) (hm : 0<m)
    (hp : ∀ p,G.A p=F.A p+B.A p) (hn : ∀ p,H.A p=F.A p-B.A p)
    (hB : Controlled B U) (e : ℝ) :
    |logAt ha e m G + logAt ha e m H - 2*logAt ha e m F| ≤ fullConstant a hm*e^2*U := by
  classical
  have hb := period_gap hr hR
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) : ε n≤1 := by
    rw [show ε n=1/((n:ℝ)+1) from rfl,div_le_iff₀ (by positivity)]
    simp
  choose s hs using fun n => exists_partition (frame hr) (show 0<ε n by unfold ε; positivity)
  let P := fun n => Classical.choice (hs n)
  choose y hy using fun n => selected (P n) hb ha hm hp hn e (he n) hB
  have h (A : Connection (frame hr)) := recover_log hb ha e m A P hε y
  have ht := ((h G).add (h H)).sub ((h F).const_mul 2)
  exact (le_of_tendsto ht.abs (Eventually.of_forall hy)).trans_eq (by unfold fullConstant;ring)

end UV.SlabPhoton.Periodic
