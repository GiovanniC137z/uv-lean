import UV.ZeroKuboVacCurrent

/-! Integrate the square of the complete current over the basepoint. The polynomial loss is harmless for the ordered path measure. No contribution is omitted for nonzero winding. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R U : ℝ} {B : Background R} {n : ℕ}
    (hr : 0<R) (hB : Control B U) {w : Wind} {D : Walk n} (hc : closed R w D)
include hr hB hc

theorem baseline_cost :
    Budget (full R) (fun z => B.field z (lift R w).2) (36*(size D ^4*U)) := by
  have hs : ‖(lift R w).2‖*R≤size D^2 := by
    by_cases h : w=0
    · rw [h,show (lift R 0).2=0 by ext i;simp [lift,orderedHopLattice],norm_zero,zero_mul]
      exact sq_nonneg _
    have hl : ‖(lift R w).2‖≤size D := by
      rw [←show ∑ j,D j=lift R w from hc]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans ((component_small Finset.univ D).trans
        (le_add_of_nonneg_left zero_le_one))
    rw [sq]
    exact mul_le_mul hl (winding_small D hr hc h) hr.le (size_nn D)
  apply (hB.base _).weaken
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity) hs 2).trans_eq (by ring)) hB.nn

theorem physical_square :
    Budget (full R) (current B D) (13048 * (1+(n:ℝ))^2*size D^4*U) := by
  have hj := budget_total (fun j => (change_cont D j B).measurable)
    (fun j => change_price hB D j)
  have hh : Continuous (fun z => B.field z (lift R w).2) := B.cf.clm_apply continuous_const
  have ht := hj.add (baseline_cost hr hB hc)
    (Finset.measurable_sum _ fun j _ => (change_cont D j B).measurable) hh.measurable
  apply (ht.congr (fun z => (cancel_all B D z hc).symm)).weaken
  rw [Fintype.card_fin]
  have hu := hB.nn
  nlinarith only [show 0≤size D^4*U by positivity,show 0≤(n:ℝ)*size D^4*U by positivity,
    show 0≤(n:ℝ)^2*size D^4*U by positivity]

end UV.SlabPhoton.Vacuum
