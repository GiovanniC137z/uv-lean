import UV.ZeroKuboVacLine
import UV.ZeroKuboVacGate

/-! Exact subtraction on a physical polygon. The scalar primitives telescope, while the horizontal field retains the full spatial winding. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R : ℝ} (B : Background R) {n : ℕ} (D : Walk n) (z : TwoBandPoint)

def across (B : Background R) (D : Walk n) (j : Fin n) (z : TwoBandPoint) :=
  ∫ r in (0:ℝ)..1,B.field (z.1+(endStep D j).1,z.2+segment D j r) (D j).2
def action (B : Background R) (D : Walk n) (j : Fin n) (z : TwoBandPoint) :=
  vertical B.scalarPart (beginStep D j).1 (endStep D j).1 (beginStep D j).2 z +
    across B D j z
def current (B : Background R) (D : Walk n) (z : TwoBandPoint) := ∑ j, action B D j z

theorem across_removed (j : Fin n) :
    residual B D j z = across B D j z - B.field z (D j).2 := by
  have hc : Continuous (fun r => B.field
      (z.1+(endStep D j).1,z.2+segment D j r) (D j).2) := by
    have hp := B.cf
    unfold segment
    fun_prop
  rw [residual,across]
  simp only [travel]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,one_smul]

def timeValue (B : Background R) (D : Walk n) (z : TwoBandPoint) (i : ℕ) :=
  ∫ s in (0:ℝ)..z.1+(origin D i).1,B.scalarPart (s,z.2)

theorem cancel_leg (j : Fin n) :
    action B D j z = changeAt B D j z + B.field z (D j).2 +
      (timeValue B D z (j.val+1)-timeValue B D z j.val) := by
  have hc : Continuous (fun s => B.scalarPart (s,z.2)) :=
    B.cs.comp (continuous_id.prodMk continuous_const)
  have ht : vertical B.scalarPart (beginStep D j).1 (endStep D j).1 0 z =
      timeValue B D z (j.val+1) - timeValue B D z j.val := by
    rw [vertical,add_zero]
    exact primitive_move _ _ hc
  rw [action,changeAt,drift,ht,across_removed]
  ring

theorem cancel_all {w : Wind} (hc : closed R w D) :
    current B D z = (∑ j,changeAt B D j z)+B.field z (lift R w).2 := by
  have ht : (∑ j : Fin n,(timeValue B D z (j.val+1)-timeValue B D z j.val))=0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => timeValue B D z (j+1)-timeValue B D z j),
      Finset.sum_range_sub]
    rw [timeValue,timeValue,origin_zero,origin_end,show ∑ j,D j=lift R w from hc]
    simp [lift]
  simp only [current,cancel_leg,Finset.sum_add_distrib,ht,add_zero,←map_sum]
  rw [←Prod.snd_sum,show ∑ j,D j=lift R w from hc]

end UV.SlabPhoton.Vacuum
