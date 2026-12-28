import UV.PairDiracRepairPulses
import UV.PairDiracRepairCausal

/-! Identify the pulse-source matrices for arbitrary finite sets of reciprocal modes, times and spin slots. The bulk propagator is exactly the slab Green function with the pre-insertion value on the jump. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix

variable {I J : Type} [DecidableEq J]

structure Grid (I J : Type) where
  mode : J → Fibre
  site : I → J
  slot : I → Slot
  time : I → ℝ

namespace Grid
variable (r : Grid I J) (T : ℝ)

def past : Sq I := Matrix.of fun i j =>
  if r.site i = r.site j ∧ r.time j < r.time i then
    evol (r.mode (r.site i)) (r.time i-r.time j) (r.slot i) (r.slot j) else 0

def kernel : Sq I := Matrix.of fun i j =>
  if r.site i = r.site j then
    before (r.mode (r.site i)) T (r.time i) (r.time j) (r.slot i) (r.slot j) else 0

def start : Matrix I (J × Slot) ℂ := Matrix.of fun i j =>
  if r.site i = j.1 then (evol (r.mode (r.site i)) (r.time i) * hole) (r.slot i) j.2 else 0

def back : Matrix (J × Slot) I ℂ := Matrix.of fun i j =>
  if r.site j = i.1 then ((closing (r.mode i.1) T:ℂ)⁻¹ •
    (hole * evol (r.mode i.1) (T-r.time j))) i.2 (r.slot j) else 0

def finish : Matrix (J × Slot) I ℂ := Matrix.of fun i j =>
  if r.site j = i.1 then (hole * evol (r.mode i.1) (T-r.time j)) i.2 (r.slot j) else 0

def base : Sq (J × Slot) := Matrix.of fun i j =>
  if i.1 = j.1 then compressed (r.mode i.1) T i.2 j.2 else 0

theorem past_retarded : Retarded r.time r.past := by
  intro i j h
  rw [past,Matrix.of_apply,if_neg (fun e => not_lt.mpr h e.2)]

variable [Fintype J]

theorem return_entry (i j : I) :
    (r.start*r.back T) i j =
      if r.site i = r.site j then -adv (r.mode (r.site i)) T
        (r.time i) (r.time j) (r.slot i) (r.slot j) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (r.site i)]
  · by_cases he : r.site i = r.site j
    · rw [if_pos he,adv,Matrix.neg_apply,neg_neg]
      have hm (p : Fibre) : evol p (r.time i) * hole *
          ((closing p T:ℂ)⁻¹ • (hole * evol p (T-r.time j))) =
          (closing p T:ℂ)⁻¹ • (evol p (r.time i) * hole * evol p (T-r.time j)) := by
        rw [mul_smul_comm,←mul_assoc,mul_assoc _ hole hole,hole_sq]
      rw [←hm,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by simp only [start,back,of_apply,if_pos rfl,if_pos he.symm]
    simp [start,back,he,Ne.symm he]
  · intro k _ hk
    simp [start,Ne.symm hk]
  · simp

theorem kernel_eq (ht : 0≤T) : r.past - r.start*r.back T = r.kernel T := by
  ext i j
  rw [Matrix.sub_apply,return_entry,past,kernel,of_apply,of_apply]
  by_cases he : r.site i=r.site j
  · rw [if_pos he,if_pos he,sub_neg_eq_add]
    by_cases hu : r.time j < r.time i
    · rw [if_pos ⟨he,hu⟩,before,if_pos hu,←jumps _ T ht,Matrix.sub_apply,sub_add_cancel]
    rw [if_neg (fun h => hu h.2),zero_add,before,if_neg hu]
  rw [if_neg (fun h => he h.1),if_neg he,if_neg he,sub_zero]

end Grid

end UV.FixedShell
