import UV.WilsonWienerPreparation
import UV.ContinueWilsonChargedShared

/-! Leading single-vertex charged loops in all four directions are
summed against one joint length frequency. The weight may correlate
all four axes, and the bounds are uniform in offsets and orientations. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus
open scoped ENNReal Matrix.Norms.L2Operator

def signedFrequency {n : ℕ} (j : Fin 4) (s : Fin n → Bool) (k : Fin n → Frequency) (q : ℤ) :=
  (∑ i, if s i then k i j else -(k i j)) + q

def axisMass {n : ℕ} (k : Fin n → Frequency) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (wilsonChargedFactor (k i))

private theorem axis_fiber (n : ℕ) (j : Fin 4) :
    ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ (s : Fin n → Bool) (q z : ℤ),
      (∑' k : Fin n → Frequency, if signedFrequency j s k q=z then axisMass k else 0) ≤ C := by
  classical
  let d := fun a : ℤ => if a=0 then (1 : ℝ≥0∞) else 0
  obtain ⟨C,finite,budget⟩ := wilson_shared_charged_uniform n j d (by simp [d])
  refine ⟨C,finite,fun s q z => ?_⟩
  convert budget s (q-z) using 1
  apply tsum_congr; intro k
  by_cases eq : signedFrequency j s k q=z
  · have v : (∑ i, if s i then k i j else -(k i j))+(q-z)=0 := by dsimp only [signedFrequency] at eq; omega
    simp only [if_pos eq,d,v,if_pos rfl,one_mul,axisMass]
  · have v : (∑ i, if s i then k i j else -(k i j))+(q-z)≠0 := by dsimp only [signedFrequency] at eq; omega
    simp only [if_neg eq,d,if_neg v,zero_mul]

/-- For each vector of visit counts, one finite constant bounds the sum
against every nonnegative joint frequency weight by its four-dimensional
ℓ¹ mass. Every charged loop uses its complete four-component momentum. -/
theorem joint_frequency_bound (r : Fin 4 → ℕ) :
    ∃ D : ℝ≥0∞, D<⊤ ∧ ∀ (W : Frequency → ℝ≥0∞) (s : (j : Fin 4) → Fin (r j) → Bool) (q : Frequency),
      (∑' k : (j : Fin 4) → Fin (r j) → Frequency,
        W (fun j => signedFrequency j (s j) (k j) (q j)) * ∏ j, axisMass (k j)) ≤ D*(∑' z,W z) := by
  classical
  choose C finite bound using fun j => axis_fiber (r j) j
  refine ⟨∏ j,C j,ENNReal.prod_lt_top fun j _ => finite j,fun W s q => ?_⟩
  let eval := fun (j : Fin 4) (k : Fin (r j) → Frequency) => signedFrequency j (s j) k (q j)
  let fiber := fun (z : Frequency) (j : Fin 4) (k : Fin (r j) → Frequency) =>
    if eval j k = z j then axisMass k else 0
  have single (k : (j : Fin 4) → Fin (r j) → Frequency) :
      W (fun j => eval j (k j)) * ∏ j,axisMass (k j) =
      ∑' z : Frequency, W z * ∏ j,fiber z j (k j) := by
    rw [tsum_eq_single (fun j => eval j (k j))]
    · simp only [fiber,if_pos rfl]
    · intro z different
      obtain ⟨j,bad⟩ : ∃ j, eval j (k j)≠z j := by
        by_contra! all; exact different (funext all).symm
      rw [prod_eq_zero (mem_univ j) (show fiber z j (k j)=0 from if_neg bad),mul_zero]
  let f := fun (k : (j : Fin 4) → Fin (r j) → Frequency) (z : Frequency) => W z * ∏ j,fiber z j (k j)
  have split : (∑' k : (j : Fin 4) → Fin (r j) → Frequency, W (fun j => eval j (k j)) * ∏ j,axisMass (k j)) =
      ∑' k,∑' z,f k z := tsum_congr single
  have fixed (z : Frequency) : (∑' k, f k z) ≤ W z*(∏ j,C j) := by
    dsimp only [f]
    rw [ENNReal.tsum_mul_left,wilson_independent_sums (fiber z)]
    exact mul_le_mul_left' (prod_le_prod' fun j _ => bound j (s j) (q j) (z j)) _
  rw [split,ENNReal.tsum_comm (f:=f)]
  exact (ENNReal.tsum_le_tsum fixed).trans_eq (ENNReal.tsum_mul_right.trans (mul_comm _ _))

/-- Joint sum for any represented matrix weight, with the original
principal denominators pₖ⁻¹ (including the mass parameter). -/
theorem principal_loops_uniform {m w : ℝ} (hm : 0<m) (hw : 0≤w) (r : Fin 4 → ℕ)
    : ∃ D : ℝ≥0∞, D<⊤ ∧ ∀ (B : ℝ) (F : Symbol), Represents B F → ∀ (s : (j : Fin 4) → Fin (r j) → Bool) (q : Frequency),
      (∑' k : (j : Fin 4) → Fin (r j) → Frequency,
        ENNReal.ofReal ‖mFourierCoeff F (fun j => signedFrequency j (s j) (k j) (q j))‖ *
        ∏ j, ∏ i, ENNReal.ofReal ((wilsonPrincipal m w (k j i))⁻¹)) ≤ D * ENNReal.ofReal B := by
  obtain ⟨C,finite,bound⟩ := joint_frequency_bound r
  let c := ENNReal.ofReal (m+4*w)⁻¹
  let M := ∏ j,c^(r j)
  have den (k : Frequency) : ENNReal.ofReal ((wilsonPrincipal m w k)⁻¹)=c*ENNReal.ofReal (wilsonChargedFactor k) := by
    rw [←ENNReal.ofReal_mul (by positivity : 0≤(m+4*w)⁻¹)]
    simp only [wilsonPrincipal,wilsonChargedFactor,mul_inv_rev,one_div,mul_comm]
  refine ⟨C*M,ENNReal.mul_lt_top finite (ENNReal.prod_lt_top fun _ _ => ENNReal.pow_lt_top (show c < ⊤ from ENNReal.ofReal_lt_top)),fun B F H s q => ?_⟩
  let W := fun z => ENNReal.ofReal ‖mFourierCoeff F z‖
  have mass : (∑' z,W z) ≤ ENNReal.ofReal B := by
    rw [←ENNReal.ofReal_tsum_of_nonneg (f:=fun z => ‖mFourierCoeff F z‖) (fun _ => norm_nonneg _) H.coefficient_bound.1]
    exact ENNReal.ofReal_le_ofReal H.coefficient_bound.2
  calc
    _ = ∑' k : (j : Fin 4) → Fin (r j) → Frequency,
        (W (fun j => signedFrequency j (s j) (k j) (q j)) * ∏ j,axisMass (k j))*M := by
      apply tsum_congr; intro k
      simp only [den,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,W,axisMass,M]
      ac_rfl
    _ ≤ (C * (∑' z,W z))*M := by rw [ENNReal.tsum_mul_right]; exact mul_le_mul_right' (bound W s q) _
    _ ≤ _ := by rw [mul_right_comm C]; exact mul_le_mul_left' mass _

end UV.WilsonWiener
