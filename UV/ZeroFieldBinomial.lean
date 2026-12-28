import UV.ZeroFieldSeries

/-! A finite translation of each homogeneous magnetic term. The coefficient of yⁿ vanishes for n above the degree, so only finite normal words occur at each order. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy
open scoped ENNReal Topology InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000

def shiftTerm (M : ℝ) (k n : ℕ) := (-1:ℝ)^n*M^(k-n)*(k.choose n:ℝ)

def block (M : ℝ) (w : ℕ → ℝ) (k n : ℕ) := w k*shiftTerm M k n

theorem shift_zero {k n : ℕ} (h : k<n) (M : ℝ) : shiftTerm M k n=0 := by
  simp [shiftTerm,Nat.choose_eq_zero_of_lt h]

theorem shift_value (M y : ℝ) (k : ℕ) :
    ∑ n∈Finset.range (k+1),y^n*shiftTerm M k n=(M-y)^k := by
  rw [sub_eq_add_neg,add_comm M,add_pow]
  apply Finset.sum_congr rfl
  intro n _
  rw [shiftTerm,show -y=y*(-1) by ring,mul_pow]
  ring

theorem shift_mass {M K : ℝ} (hM : 0≤M) (_hK : 0≤K) (k : ℕ) :
    ∑ n∈Finset.range (k+1),|shiftTerm M k n| * K^n=(M+K)^k := by
  rw [add_comm M,add_pow]
  apply Finset.sum_congr rfl
  intro n _
  rw [shiftTerm,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_nonneg (pow_nonneg hM _),abs_of_nonneg (Nat.cast_nonneg _)]
  ring

theorem finite_row {E : Type*} [AddCommGroup E] [TopologicalSpace E] [T2Space E]
    {f : ℕ → E} {k : ℕ} (h : ∀ i,k < i → f i=0) :
    HasSum f (∑ n∈Finset.range (k+1),f n) :=
  hasSum_sum_of_ne_finset_zero (fun i hi => h i (by simpa using hi))

def budget (M K : ℝ) (w : ℕ → ℝ) (p : ℕ × ℕ) :=
  |block M w p.1 p.2| * K^p.2

theorem budget_row {M K : ℝ} (hM : 0≤M) (hK : 0≤K) (w : ℕ → ℝ) (k : ℕ) :
    HasSum (fun n => budget M K w (k,n)) (|w k| * (M+K)^k) := by
  have he : ∑ n∈Finset.range (k+1),budget M K w (k,n)=|w k| * (M+K)^k := by
    rw [←shift_mass hM hK,Finset.mul_sum]
    simp only [budget,block,abs_mul,mul_assoc]
  rw [←he]
  exact finite_row (k:=k) fun n hn => by simp [budget,block,shift_zero hn]

theorem budget_sum {M K : ℝ} (hM : 0≤M) (hK : 0≤K) {w : ℕ → ℝ}
    (hw : Summable (fun k => |w k| * (M+K)^k)) :
    Summable (budget M K w) := by
  have h := budget_row hM hK w
  exact (summable_prod_of_nonneg (f:=budget M K w)
    (fun p => mul_nonneg (abs_nonneg _) (pow_nonneg hK _))).mpr
      ⟨fun k => (h k).summable,hw.congr fun k => (h k).tsum_eq.symm⟩

end UV.HorizontalField