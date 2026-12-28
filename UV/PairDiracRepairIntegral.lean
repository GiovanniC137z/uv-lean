import UV.PairDiracRepairVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrate a smooth chamber exactly. The endpoint values for the primitive are the appropriate one-sided limits, independent of the convention at a jump. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p r : Fibre) (T t s : ℝ)

def insertion (u : ℝ) := green p T t u * (generator p - generator r) * green r T u s
def primitive (b d : Bool) (u : ℝ) := branch p T b t u * branch r T d u s

theorem segment (b d : Bool) {a c : ℝ} (hac : a ≤ c)
    (hc : ∀ u ∈ Ioo a c, green p T t u = branch p T b t u ∧
      green r T u s = branch r T d u s) :
    IntervalIntegrable (insertion p r T t s) volume a c ∧
    (∫ u in a..c, insertion p r T t s u) =
      primitive p r T t s b d c - primitive p r T t s b d a := by
  have hi : IntervalIntegrable (insertion p r T t s) volume a c := by
    let f := fun u => branch p T b t u * (generator p - generator r) * branch r T d u s
    have hf : Continuous f :=
      ((continuous_iff_continuousAt.mpr fun u =>
        (branch_second p T b t u).continuousAt).mul continuous_const).mul
          (continuous_iff_continuousAt.mpr fun u => (branch_first r T d u s).continuousAt)
    have hfi := hf.intervalIntegrable a c (μ := volume)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hac] at hfi ⊢
    refine hfi.congr_fun (fun u hu => ?_) measurableSet_Ioo
    rw [insertion,(hc u hu).1,(hc u hu).2]
  refine ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac
    (f := primitive p r T t s b d)
    (continuous_iff_continuousAt.mpr (fun u =>
      (product_step p T r b d t s u).continuousAt)).continuousOn (fun u hu => ?_) hi⟩
  rw [insertion,(hc u hu).1,(hc u hu).2]
  exact product_step p T r b d t s u

theorem at_start : primitive p r T t s true false 0 = 0 := by
  change ret p T t 0 * adv r T 0 s = 0
  rw [ret,neg_zero,evol_zero,mul_one,smul_mul_assoc,mul_assoc,initial,mul_zero,smul_zero]

theorem at_end : primitive p r T t s false true T = 0 := by
  change adv p T t T * ret r T T s = 0
  rw [adv,sub_self,evol_zero,mul_one,neg_mul,smul_mul_assoc,mul_assoc,terminal,
    mul_zero,smul_zero,neg_zero]

theorem jump_left (hT : 0≤T) (d : Bool) :
    primitive p r T t s true d t - primitive p r T t s false d t =
      branch r T d t s := by
  rw [primitive,primitive,←sub_mul]
  change (ret p T t t - adv p T t t)*_ = _
  rw [jump_diagonal p T hT,one_mul]

theorem jump_right (hT : 0≤T) (b : Bool) :
    primitive p r T t s b true s - primitive p r T t s b false s =
      branch p T b t s := by
  rw [primitive,primitive,←mul_sub]
  change _ * (ret r T s s - adv r T s s) = _
  rw [jump_diagonal r T hT,mul_one]

end UV.FixedShell
