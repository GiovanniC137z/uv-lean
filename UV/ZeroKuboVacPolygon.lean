import UV.ZeroKuboVacData
import UV.ContinueTwoBandFourierPhysicalPath

/-! The lifted ordered polygon on the carrier chart of the fixed sector plane. Its time coordinate closes. Its spatial coordinate can accumulate any integer winding. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Step := OrderedHopStep
abbrev Walk (n : ℕ) := Fin n → Step
abbrev Wind := OrderedHopWinding
def lift (R : ℝ) (w : Wind) : Step := (0,orderedHopLattice (side R) w)

variable {n : ℕ} {R : ℝ}

def entry (D : Walk n) (i : ℕ) : Step := if h : i<n then D ⟨i,h⟩ else 0
def origin (D : Walk n) (j : ℕ) := ∑ i ∈ Finset.range j,entry D i
def length (D : Walk n) := ∑ i,orderedHopLength (D i)
def size (D : Walk n) := 1+length D
def closed (R : ℝ) (w : Wind) (D : Walk n) := ∑ j,D j=lift R w

variable (D : Walk n)

theorem entry_at (i : Fin n) : entry D i.val = D i := by simp [entry,i.isLt]
theorem origin_zero : origin D 0=0 := by simp [origin]
theorem origin_succ (j : Fin n) : origin D (j.val+1)=origin D j.val + D j := by
  rw [origin,Finset.sum_range_succ,entry_at];rfl
theorem origin_end : origin D n = ∑ j,D j := by
  simp only [origin,←Fin.sum_univ_eq_sum_range,entry_at]
theorem origin_cont (j : ℕ) : Continuous (fun X : Walk n => origin X j) := by
  refine continuous_finset_sum _ fun i _ => ?_
  by_cases h : i<n
  · simp only [entry,dif_pos h];exact continuous_apply _
  simp only [entry,dif_neg h];exact continuous_const

theorem length_nn : 0≤length D := Finset.sum_nonneg fun _ _ => orderedHop_length_nonneg _
theorem size_nn : 0≤size D := add_nonneg zero_le_one (length_nn _)

theorem step_size (j : Fin n) : orderedHopLength (D j)≤size D :=
  (Finset.single_le_sum (f:=fun i => orderedHopLength (D i))
    (fun i _ => orderedHop_length_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem component_small {ι : Type} (s : Finset ι) (f : ι → Step) :
    orderedHopLength (∑ i∈s,f i) ≤ ∑ i∈s,orderedHopLength (f i) := by
  simp only [orderedHopLength,Prod.fst_sum,Prod.snd_sum,Finset.sum_add_distrib]
  exact add_le_add (Finset.abs_sum_le_sum_abs ..) (norm_sum_le ..)

theorem origin_size (j : ℕ) (h : j≤n) : orderedHopLength (origin D j) ≤ size D := by
  apply (component_small (Finset.range j) (entry D)).trans
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => orderedHopLength (entry D i))
    (Finset.range_mono h) (fun i _ _ => orderedHop_length_nonneg _)
  apply hs.trans
  simp only [←Fin.sum_univ_eq_sum_range,entry_at,size,length]
  exact le_add_of_nonneg_left zero_le_one

theorem winding_small (hr : 0<R) {w : Wind} (hc : closed R w D) (hw : w≠0) :
    R≤size D := by
  have hs : R≤side R := by unfold side;nlinarith [Real.pi_gt_three]
  apply hs.trans
  apply (orderedHop_lattice_gap (side_pos hr).le hw).trans
  have he := component_small Finset.univ D
  rw [show ∑ j,D j=lift R w from hc] at he
  simp only [orderedHopLength,lift,abs_zero,zero_add] at he
  exact he.trans (le_add_of_nonneg_left zero_le_one)

end UV.SlabPhoton.Vacuum
