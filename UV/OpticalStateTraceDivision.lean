import UV.OpticalStateTracePolar

/-! Equality of the integrated coefficients propagates through the common vacuum division and the connected logarithm. This step concerns the complex sums. Absolute majorants may depend on the chosen columns. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff
variable {A A' D D' : ℕ → Coeff}

theorem solve_eq {B B' : ℕ → ℕ → Coeff}
    (a : ∀ n, sum (A n) = sum (A' n)) (b : ∀ n i, sum (B n i) = sum (B' n i)) (n : ℕ) :
    sum (solve A B n) = sum (solve A' B' n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [solve_value,solve_value A',a]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [b,ih i.val i.isLt]

theorem division_eq (a : ∀ n, sum (A n) = sum (A' n))
    (d : ∀ n, sum (D n) = sum (D' n)) (n : ℕ) :
    sum (quotient (sum (D 0)) A D n) = sum (quotient (sum (D' 0)) A' D' n) := by
  unfold quotient
  apply solve_eq
  · intro i;rw [sum_scale,sum_scale,a,d]
  intro i j
  rw [sum_scale,sum_scale,d,d]

theorem log_eq (d : ∀ n, sum (D n) = sum (D' n)) (n : ℕ) :
    sum (logarithm D n) = sum (logarithm D' n) := by
  rw [logarithm,logarithm,sum_scale,sum_scale]
  refine congrArg (_ * ·) (division_eq ?_ d n)
  intro j
  rw [derivative,derivative,sum_scale,sum_scale,d]

end UV.OpticalMoment.StateTrace
