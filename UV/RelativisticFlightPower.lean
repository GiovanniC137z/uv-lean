import UV.RelativisticFlightIncrement

/-! A finite polynomial Taylor bound. The linear response is kept signed and the entire higher remainder is charged to a single squared increment. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

def remain (l:ℕ):ℝ:= ∑ i∈Finset.range (l-1),(2:ℝ)^i * l.choose (i+2)
theorem remain_nn (l:ℕ):0≤remain l:=Finset.sum_nonneg fun _ _=>by positivity

theorem lower_abs {j n:ℕ} (b:j≤2*n) (x:ℝ):|x^j|≤1+x^(2*n):=by
  rw [abs_pow]
  rcases le_total |x| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by rw [pow_mul];positivity))
  refine (pow_le_pow_right₀ h b).trans ?_
  rw [pow_mul,sq_abs,←pow_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem expand (x y:ℝ) {l:ℕ} (hl:2≤l):
    (x+y)^l=x^l+l*(x^(l-1)*y)+
      ∑ i∈Finset.range (l-1),y^(i+2)*x^(l-(i+2))*l.choose (i+2):=by
  rw [add_comm x,add_pow,Finset.sum_range_succ']
  conv_lhs => lhs;rw [show l=l-1+1 from by omega,Finset.sum_range_succ']
  simp only [show l-1+1=l from by omega,zero_add,pow_one,Nat.choose_one_right,pow_zero,
    Nat.sub_zero,one_mul,Nat.choose_zero_right,Nat.cast_one,mul_one]
  ring

theorem expansion_bound (x:ℝ) {y:ℝ} (a:|y|≤2) {n:ℕ} (hn:0<n):
    (x+y)^(2*n)≤x^(2*n)+(2*n:ℕ)*(x^(2*n-1)*y)+remain (2*n)*((1+x^(2*n))*y^2):=by
  rw [expand x y (by omega:2≤2*n),remain,Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _=>?_)
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,pow_add,sq_abs,abs_of_nonneg (Nat.cast_nonneg ((2*n).choose (i+2)): (0:ℝ)≤_)]
  have b:=lower_abs (n:=n) (Nat.sub_le (2*n) (i+2)) x
  calc
    _ ≤ 2^i*y^2*(1+x^(2*n))*((2*n).choose (i+2):ℝ):=by
      have z:0≤1+x^(2*n):=by rw [pow_mul];positivity
      gcongr
    _ = _ :=by ring


end UV.Flight
