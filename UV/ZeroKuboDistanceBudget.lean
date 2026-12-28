import UV.ZeroKuboAverageLink
import UV.ZeroKuboPhysicalRates

/-! Exponential endpoint weights absorb the squared distance from a root. The final coefficient is independent of R and all quadrature choices. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open FiniteHop Real
variable {R a m U : ℝ} {hr : 0<R} {B : Connection (frame hr)} {I : Type} {ε : ℝ}
  (P : Partition (frame hr) ε I) (hm : 0<m) (e : ℝ)
def fees (P : Partition (frame hr) ε I) (B : Connection (frame hr)) (a m e : ℝ)
    (o : I × Fin 4) (y : V) : Table (I × Fin 4) :=
  Matrix.of fun i j => factor P m i j * toll B e (P.pt o.1) (P.pt i.1) (P.pt j.1) a y
def allowance (a s : ℝ) := expense a 2*(2/s^2) + expense a 4
def budgetConstant (a : ℝ) (hm : 0<m) := (8/m)*allowance a ((chooseRates a hm).s/2)

theorem allowance_nn (a s : ℝ) : 0≤allowance a s :=
  add_nonneg (mul_nonneg (expense_nn ..) (by positivity)) (expense_nn ..)
theorem budget_nn (a : ℝ) : 0≤budgetConstant a hm :=
  mul_nonneg (by positivity) (allowance_nn ..)

theorem squared_price {s t : ℝ} (hs : 0<s) (ht : 0≤t) :
    t^2≤(2/s^2)*exp (s*t) := by
  have h := pow_div_factorial_le_exp (s*t) (mul_nonneg hs.le ht) 2
  norm_num [Nat.factorial] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith

theorem pair_price (a : ℝ) {s d f : ℝ} (hs : 0<s) (hd : 0≤d) (hf : 0≤f) :
    expense a 2*d^2 + expense a 4 ≤ allowance a s * exp (s*d) * exp (s*f) := by
  apply le_trans _ (le_mul_of_one_le_right
    (mul_nonneg (allowance_nn ..) (exp_pos _).le) (one_le_exp (by positivity)))
  rw [allowance,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (squared_price hs hd) (expense_nn ..))
    (le_mul_of_one_le_right (expense_nn ..) (one_le_exp (by positivity)))

theorem mark_budget (ha : 0<a) (hb : Spaced (frame hr)) (hB : Controlled B U)
    (o : I × Fin 4) :
    Budget (cellVolume (frame hr)) (mesh P) ((chooseRates a hm).s/2) o
      (budgetConstant a hm * e^2 * U) (fees P B a m e o) := by
  let M := mesh P
  refine ⟨mul_nonneg (mul_nonneg (budget_nn hm a) (sq_nonneg _)) hB.nonneg,?_,?_⟩
  · intro i j
    exact (toll_int B e _ _ _ hb ha).const_mul _
  intro i j
  simp only [fees,Matrix.of_apply,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (toll_price hB e (P.pt o.1) (P.pt i.1) (P.pt j.1) hb ha) (factor_pos P hm i j)).trans
  have h := pair_price a (half_pos (chooseRates a hm).s0) (M.d0 o i) (M.d0 o j)
  have hu := hB.nonneg
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (show 0≤8*e^2*U by positivity)) (factor_pos P hm i j)).trans_eq
  unfold budgetConstant reach factor M
  ring

end UV.SlabPhoton.Periodic
