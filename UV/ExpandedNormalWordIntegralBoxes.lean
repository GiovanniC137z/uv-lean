import UV.ExpandedNormalWordDyadic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Explicit dyadic boxes for the continuous normal-word block kernel. -/

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace UV.ExpandedNormalWord

variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E]

def blockDomain : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Ici 1

def dyadicBox (k : B → ℕ) : Set (B → ℝ) :=
  Set.pi Set.univ fun v => Set.Ico ((2 : ℝ) ^ k v) ((2 : ℝ) ^ (k v + 1))

def boxVolume (k : B → ℕ) : ℝ := ∏ v, (2 : ℝ) ^ k v

def blockKernel (d : B → ℝ) (src dst : E → B) (x : B → ℝ) : ℝ :=
  (∏ v, x v ^ (d v - 1)) * ∏ e, min (x (src e)) (x (dst e))

omit [Fintype B] [DecidableEq B] in
theorem mem_blockDomain {x : B → ℝ} : x ∈ blockDomain ↔ ∀ v, 1 ≤ x v := by
  simp only [blockDomain, Set.mem_pi, Set.mem_univ, Set.mem_Ici, true_implies]

omit [Fintype B] [DecidableEq B] in
theorem mem_dyadicBox {k : B → ℕ} {x : B → ℝ} :
    x ∈ dyadicBox k ↔ ∀ v, (2 : ℝ) ^ k v ≤ x v ∧ x v < (2 : ℝ) ^ (k v + 1) := by
  simp [dyadicBox, Set.mem_pi]

omit [DecidableEq B] in
theorem measurableSet_dyadicBox (k : B → ℕ) : MeasurableSet (dyadicBox k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

omit [Fintype B] [DecidableEq B] in
theorem dyadicBox_subset_domain (k : B → ℕ) : dyadicBox k ⊆ blockDomain := by
  intro x hx
  apply mem_blockDomain.mpr
  intro v
  exact (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ))).trans ((mem_dyadicBox.mp hx v).1)

omit [Fintype B] [DecidableEq B] in
theorem dyadicBox_coordinate_pos {k : B → ℕ} {x : B → ℝ} (hx : x ∈ dyadicBox k) (v : B) :
    0 < x v := lt_of_lt_of_le (by norm_num) (mem_blockDomain.mp (dyadicBox_subset_domain k hx) v)

omit [Fintype B] [DecidableEq B] in
theorem dyadicBoxes_cover : (⋃ k : B → ℕ, dyadicBox k) = blockDomain := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact dyadicBox_subset_domain k hk
  · intro hx
    have hnear (v : B) := exists_nat_pow_near (mem_blockDomain.mp hx v)
      (by norm_num : 1 < (2 : ℝ))
    choose k hk using hnear
    exact Set.mem_iUnion.mpr ⟨k, mem_dyadicBox.mpr hk⟩

omit [Fintype B] [DecidableEq B] in
theorem dyadicBoxes_disjoint : Pairwise (fun k l : B → ℕ => Disjoint (dyadicBox k) (dyadicBox l)) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hkl
  funext v
  have hk := mem_dyadicBox.mp hx v
  have hl := mem_dyadicBox.mp hy v
  apply le_antisymm
  · by_contra h
    have hpow : (2 : ℝ) ^ (l v + 1) ≤ (2 : ℝ) ^ k v :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (hpow.trans hk.1)) hl.2
  · by_contra h
    have hpow : (2 : ℝ) ^ (k v + 1) ≤ (2 : ℝ) ^ l v :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (hpow.trans hl.1)) hk.2

theorem dyadic_width (n : ℕ) : (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n = (2 : ℝ) ^ n := by
  rw [pow_succ]
  ring

omit [DecidableEq B] in
theorem dyadicBox_volume_ne_top (k : B → ℕ) : volume (dyadicBox k) ≠ ⊤ := by
  rw [dyadicBox, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

omit [DecidableEq B] in
theorem dyadicBox_volume_toReal (k : B → ℕ) :
    (volume (dyadicBox k)).toReal = boxVolume k := by
  rw [dyadicBox, Real.volume_pi_Ico_toReal]
  · simp only [dyadic_width, boxVolume]
  · intro v
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)

omit [DecidableEq B] in
theorem boxVolume_pos (k : B → ℕ) : 0 < boxVolume k := by
  exact Finset.prod_pos fun _ _ => pow_pos (by norm_num) _

theorem rpow_dyadic_comparison (a A x : ℝ) (hA : 0 < A) (hlo : A ≤ x)
    (hhi : x ≤ 2 * A) :
    (2 : ℝ) ^ (-|a|) * A ^ a ≤ x ^ a ∧ x ^ a ≤ (2 : ℝ) ^ |a| * A ^ a := by
  have h1 : 1 ≤ x / A := (le_div_iff₀ hA).mpr (by simpa using hlo)
  have h2 : x / A ≤ 2 := (div_le_iff₀ hA).mpr hhi
  have hpos : 0 < x / A := zero_lt_one.trans_le h1
  have hfac : x ^ a = (x / A) ^ a * A ^ a := by
    rw [←Real.mul_rpow hpos.le hA.le, div_mul_cancel₀ _ hA.ne']
  rw [hfac]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hA _).le
    exact (Real.rpow_le_rpow_of_nonpos hpos h2 (neg_nonpos.mpr (abs_nonneg a))).trans
      (Real.rpow_le_rpow_of_exponent_le h1 (neg_abs_le a))
  · apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hA _).le
    exact (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self a)).trans
      (Real.rpow_le_rpow hpos.le h2 (abs_nonneg a))

theorem dyadic_min (m n : ℕ) :
    min ((2 : ℝ) ^ m) ((2 : ℝ) ^ n) = (2 : ℝ) ^ min m n := by
  rcases le_total m n with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_right₀ (by norm_num) h)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_right₀ (by norm_num) h)]

omit [DecidableEq B] in
theorem blockKernel_pos_on_domain (d : B → ℝ) (src dst : E → B)
    {x : B → ℝ} (hx : x ∈ blockDomain) : 0 < blockKernel d src dst x := by
  have hp (v : B) : 0 < x v := zero_lt_one.trans_le (mem_blockDomain.mp hx v)
  exact mul_pos (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (hp _) _)
    (Finset.prod_pos fun _ _ => lt_min (hp _) (hp _))

omit [DecidableEq B] in
theorem continuousOn_blockKernel_dyadicBox
    (d : B → ℝ) (src dst : E → B) (k : B → ℕ) :
    ContinuousOn (blockKernel d src dst) (dyadicBox k) := by
  apply ContinuousOn.mul
  · apply continuousOn_finset_prod
    intro v _
    exact (continuous_apply v).continuousOn.rpow_const
      (fun x hx => Or.inl (dyadicBox_coordinate_pos hx v).ne')
  · apply continuousOn_finset_prod
    intro e _
    exact ((continuous_apply (src e)).min (continuous_apply (dst e))).continuousOn

end UV.ExpandedNormalWord
