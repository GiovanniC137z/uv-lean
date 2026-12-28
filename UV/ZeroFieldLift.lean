import UV.ZeroFieldBinomial

/-! Absolute interchange of the degree and multiplier sums with arbitrary Banach-valued coefficients. The comparison is simultaneous over all pairs of indices. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy
open scoped ENNReal Topology InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000

variable {M K C : ℝ} {w : ℕ → ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {A : ℕ → E}

def translate (M : ℝ) (w : ℕ → ℝ) (n : ℕ) := ∑' k,block M w k n

def word (M : ℝ) (A : ℕ → E) (k : ℕ) :=
  ∑ n∈Finset.range (k+1),shiftTerm M k n • A n

theorem block_column (hK : 0<K) (hs : Summable (budget M K w)) (n : ℕ) :
    HasSum (fun k => block M w k n) (translate M w n) := by
  have h : Summable (fun k => |block M w k n| * K^n) := hs.prod_symm.prod_factor n
  have hi : Summable (fun k => |block M w k n|) :=
    (h.mul_right (K^n)⁻¹).congr fun k => by
      dsimp
      rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero n hK.ne'),mul_one]
  exact (Summable.of_norm (by simpa only [Real.norm_eq_abs] using hi :
    Summable (fun k => ‖block M w k n‖))).hasSum

theorem double_sum (hs : Summable (budget M K w)) (ha : ∀ n,‖A n‖≤C*K^n) :
    Summable (fun p : ℕ × ℕ => block M w p.1 p.2 • A p.2) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hs.mul_left C)
  intro p
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (ha p.2) (abs_nonneg _)).trans_eq (by unfold budget;ring)

theorem lift_identity (hK : 0<K) (hs : Summable (budget M K w))
    (ha : ∀ n,‖A n‖≤C*K^n) :
    HasSum (fun k => w k • word M A k) (∑' n,translate M w n • A n) := by
  have h := double_sum hs ha
  have hh : HasSum (fun n => translate M w n • A n)
      (∑' p : ℕ × ℕ, block M w p.1 p.2 • A p.2) :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h.hasSum).prod_fiberwise
      (fun n => (block_column hK hs n).smul_const (A n))
  rw [hh.tsum_eq]
  apply h.hasSum.prod_fiberwise
  intro k
  rw [word,Finset.smul_sum]
  simp only [←mul_smul]
  exact finite_row (k:=k) fun n hn => by simp [shift_zero hn]

theorem scalar_translation (hK : 0<K) (hs : Summable (budget M K w)) {y : ℝ} (hy : |y|≤K) :
    HasSum (fun n => y^n*translate M w n) (∑' k,w k*(M-y)^k) := by
  have ha (n : ℕ) : ‖y^n‖≤1*K^n := by
    rw [one_mul,norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy n
  have h := double_sum hs ha
  have he (k : ℕ) : word M (fun n => y^n) k=(M-y)^k := by
    rw [word,←shift_value]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hh := lift_identity hK hs ha
  simp only [he,smul_eq_mul] at hh
  rw [hh.tsum_eq]
  have ht : HasSum (fun n => translate M w n • y^n)
      (∑' p : ℕ × ℕ, block M w p.1 p.2 • y^p.2) :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h.hasSum).prod_fiberwise
      (fun n => (block_column hK hs n).smul_const (y^n))
  have hu : Summable (fun n => translate M w n*y^n) := ht.summable
  exact hu.hasSum.congr_fun (fun _ => mul_comm _ _)

end UV.HorizontalField