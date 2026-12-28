import UV.PairDiracRepairTransfer

/-! Removal of diagonal vacuum cycles at the source. Every surviving closed word carries either an explicit marked hopping or a full-minus-empty Green difference. The single-slot odd term vanishes before the trace is integrated. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix

variable {A : Type} [Ring A]

def bridgeSum (u v w : A) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), v^i * w * u^(n-i)

theorem bridge_step (u v w : A) (n : ℕ) :
    bridgeSum u v w (n+1) = bridgeSum u v w n * u + v^(n+1)*w := by
  rw [bridgeSum,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,
    bridgeSum,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [show n+1-i=n-i+1 by have h := Finset.mem_range.mp hi; omega,
    pow_succ,←mul_assoc]

theorem bridge_power (u v : A) (n : ℕ) :
    u^(n+1) - v^(n+1) = bridgeSum u v (u-v) n := by
  induction n with
  | zero => simp [bridgeSum]
  | succ n ih =>
    rw [bridge_step,←ih,pow_succ u (n+1),pow_succ v (n+1),sub_mul,mul_sub]
    abel

theorem bridge_add (u v w z : A) (n : ℕ) :
    bridgeSum u v (w+z) n = bridgeSum u v w n + bridgeSum u v z n := by
  simp only [bridgeSum,mul_add,add_mul,Finset.sum_add_distrib]

theorem remove_diagonal (D S C P : A) (n : ℕ) :
    (D*(C+P))^(n+1) - (S*C)^(n+1) =
      bridgeSum (D*(C+P)) (S*C) ((D-S)*(C+P)) n +
      bridgeSum (D*(C+P)) (S*C) (S*P) n := by
  rw [bridge_power,←bridge_add,show D*(C+P)-S*C = (D-S)*(C+P)+S*P by
    rw [sub_mul,mul_add S]; abel]

theorem linear_removal (p : Fibre) {T : ℝ} (ht : 0≤T) (t : ℝ) (C : Spin)
    (u : ℂ) (x : K) :
    (before p T t t * (C+u • alpha x)).trace -
        (before (empty p) T t t * C).trace =
      ((before p T t t - before (empty p) T t t) * (C+u • alpha x)).trace := by
  rw [←trace_sub,show before p T t t * (C+u • alpha x) - before (empty p) T t t * C =
      (before p T t t - before (empty p) T t t) * (C+u • alpha x) +
      before (empty p) T t t * (u • alpha x) by rw [sub_mul,mul_add (before (empty p) T t t)]; abel,
    trace_add,mul_smul_comm,trace_smul,before_off p ht,smul_zero,add_zero]

end UV.FixedShell
