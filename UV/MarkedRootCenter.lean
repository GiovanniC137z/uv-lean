import UV.MarkedRootWord
import UV.ContinueNormalLatticePackets

/-! A single center controls all weighted segment shifts on the
closed time simplex. There is no lower bound on any fraction. -/
noncomputable section
open Real MeasureTheory
namespace UV.MarkedRoot

variable {ι : Type*} [Fintype ι]

def center (w : ι → ℝ) (c : ι → OSFourSpace) := ∑ i, w i • c i

theorem center_le {w : ι → ℝ} (hp : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (c : ι → OSFourSpace) {P : ℝ} (hc : ∀ i, ‖c i‖ ≤ P) : ‖center w c‖ ≤ P := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i*P := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,norm_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hc i) (hp i)
    _ = P := by rw [←Finset.sum_mul,h1,one_mul]

theorem center_sq {w : ι → ℝ} (hp : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (c : ι → OSFourSpace) (a k : OSFourSpace) :
    ‖k+(a+center w c)‖^2 ≤ wordEnergy w c a k := by
  let x := fun i => ‖k+a+c i‖
  let M := ∑ i, w i*x i
  have b : ‖k+(a+center w c)‖ ≤ M := by
    have he : k+(a+center w c) = ∑ i, w i • (k+a+c i) := by
      simp_rw [smul_add (w _) (k+a)]
      rw [Finset.sum_add_distrib,←Finset.sum_smul,h1,one_smul,add_assoc,center]
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun i _ => by rw [norm_smul,norm_of_nonneg (hp i)]
  have he : 0 ≤ ∑ i, w i * (x i - M)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have h : (∑ i, w i * (x i - M)^2) = wordEnergy w c a k - M^2 := by
    calc
      _ = ∑ i, (w i*x i^2 + w i*M^2 - w i*x i*(2*M)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ i, w i*x i^2) + (∑ i, w i)*M^2 - M*(2*M) := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul]
      _ = _ := by rw [h1];change wordEnergy w c a k + 1*M^2 - M*(2*M) = _;ring
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans (by linarith)

theorem word_gap {w : ι → ℝ} (hp : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (c : ι → OSFourSpace) (a k : OSFourSpace) {δ : ℝ}
    (hd : 0 ≤ δ) (hg : ∀ i, δ ≤ ‖k+a+c i‖) : δ^2 ≤ wordEnergy w c a k := by
  calc
    _ = ∑ i, w i*δ^2 := by rw [←Finset.sum_mul,h1,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd (hg i) _) (hp i)

end UV.MarkedRoot
