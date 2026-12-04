import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Measure.Count
import Lean.Elab.Tactic.Ext
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs

/-!
The exact dyadic lattice criterion for a finite graph of normal-word blocks.
The edge type is finite and its endpoints are arbitrary: loops and repeated
edges are counted with their actual multiplicity. This file addresses the
discrete summability step, not the heat-kernel reduction to that step.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace UV.ExpandedNormalWord

variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E]

def subsetCost (d : B → ℝ) (src dst : E → B) (S : Finset B) : ℝ :=
  (∑ v ∈ S, d v) + ∑ e, if src e ∈ S ∧ dst e ∈ S then 1 else 0

def exponent (d : B → ℝ) (src dst : E → B) (k : B → ℕ) : ℝ :=
  (∑ v, d v * (k v : ℝ)) + ∑ e, ((min (k (src e)) (k (dst e)) : ℕ) : ℝ)

def dyadicWeight (d : B → ℝ) (src dst : E → B) (k : B → ℕ) : ℝ :=
  (2 : ℝ) ^ exponent d src dst k

def levelSet (k : B → ℕ) (h : ℕ) : Finset B :=
  Finset.univ.filter fun v => h < k v

def drop (k : B → ℕ) (v : B) : ℕ := k v - 1

omit [Fintype B] in
@[simp] theorem subsetCost_empty (d : B → ℝ) (src dst : E → B) :
    subsetCost d src dst ∅ = 0 := by
  simp [subsetCost]

omit [DecidableEq B] in
@[simp] theorem exponent_zero (d : B → ℝ) (src dst : E → B) :
    exponent d src dst (fun _ => 0) = 0 := by
  simp [exponent]

omit [DecidableEq B] in
theorem dyadicWeight_pos (d : B → ℝ) (src dst : E → B) (k : B → ℕ) :
    0 < dyadicWeight d src dst k := Real.rpow_pos_of_pos (by norm_num) _

theorem nat_cast_drop_add (n : ℕ) :
    (n : ℝ) = ((n - 1 : ℕ) : ℝ) + (if 0 < n then 1 else 0) := by
  cases n <;> simp

theorem min_cast_drop_add (a b : ℕ) :
    ((min a b : ℕ) : ℝ) = ((min (a - 1) (b - 1) : ℕ) : ℝ) +
      (if 0 < a ∧ 0 < b then 1 else 0) := by
  cases a <;> cases b <;> simp [min_add_add_right]

theorem exponent_drop (d : B → ℝ) (src dst : E → B) (k : B → ℕ) :
    exponent d src dst k = exponent d src dst (drop k) +
      subsetCost d src dst (levelSet k 0) := by
  classical
  have hv (v : B) : d v * (k v : ℝ) =
      d v * (drop k v : ℝ) + (if 0 < k v then d v else 0) := by
    rw [nat_cast_drop_add (k v)]
    simp only [drop, mul_add, mul_ite, mul_one, mul_zero]
  have he (e : E) : ((min (k (src e)) (k (dst e)) : ℕ) : ℝ) =
      ((min (drop k (src e)) (drop k (dst e)) : ℕ) : ℝ) +
        (if 0 < k (src e) ∧ 0 < k (dst e) then 1 else 0) :=
    min_cast_drop_add _ _
  unfold exponent
  simp_rw [hv, he]
  simp only [Finset.sum_add_distrib, subsetCost, levelSet, Finset.sum_filter,
    Finset.mem_filter, Finset.mem_univ, true_and]
  ring

omit [DecidableEq B] in
theorem levelSet_drop (k : B → ℕ) (h : ℕ) :
    levelSet (drop k) h = levelSet k (h + 1) := by
  ext v
  simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and, drop]
  omega

omit [DecidableEq B] in
theorem mass_drop (k : B → ℕ) :
    (∑ v, (k v : ℝ)) = (∑ v, (drop k v : ℝ)) +
      ((levelSet k 0).card : ℝ) := by
  classical
  simp_rw [nat_cast_drop_add (k _)]
  simp [drop, levelSet, Finset.sum_add_distrib, Finset.sum_boole]

theorem exponent_eq_sum_level_cost (d : B → ℝ) (src dst : E → B)
    (N : ℕ) (k : B → ℕ) (hk : ∀ v, k v ≤ N) :
    exponent d src dst k =
      ∑ h ∈ Finset.range N, subsetCost d src dst (levelSet k h) := by
  induction N generalizing k with
  | zero =>
      have : k = fun _ => 0 := funext fun v => Nat.eq_zero_of_le_zero (hk v)
      simp [this]
  | succ N ih =>
      have hd : ∀ v, drop k v ≤ N := by intro v; have := hk v; dsimp [drop]; omega
      rw [exponent_drop, ih (drop k) hd, Finset.sum_range_succ']
      simp_rw [levelSet_drop]

theorem exists_uniform_negative_margin (d : B → ℝ) (src dst : E → B)
    (hneg : ∀ S : Finset B, S.Nonempty → subsetCost d src dst S < 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ S : Finset B,
      subsetCost d src dst S ≤ -η * (S.card : ℝ) := by
  classical
  let T : Finset (Finset B) := Finset.univ.filter Finset.Nonempty
  by_cases hT : T.Nonempty
  · obtain ⟨S, hS, hmin⟩ := T.exists_min_image
      (fun S => -subsetCost d src dst S / (S.card : ℝ)) hT
    have hSn : S.Nonempty := (Finset.mem_filter.mp hS).2
    have hcS : 0 < (S.card : ℝ) := by exact_mod_cast hSn.card_pos
    refine ⟨-subsetCost d src dst S / (S.card : ℝ),
      div_pos (neg_pos.mpr (hneg S hSn)) hcS, ?_⟩
    intro R
    by_cases hR : R.Nonempty
    · have hcR : 0 < (R.card : ℝ) := by exact_mod_cast hR.card_pos
      have hm := hmin R (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)
      have hm' := (le_div_iff₀ hcR).mp hm
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR]
      simp
  · refine ⟨1, by norm_num, ?_⟩
    intro S
    have hS : S = ∅ := by
      by_contra hS
      exact hT ⟨S, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hS⟩⟩
    simp [hS]

omit [Fintype B] in
theorem subsetCost_eq_sum_add_internal_edge_count
    (d : B → ℝ) (src dst : E → B) (S : Finset B) :
    subsetCost d src dst S = (∑ v ∈ S, d v) +
      ((Finset.univ.filter fun e => src e ∈ S ∧ dst e ∈ S).card : ℝ) := by
  classical
  simp [subsetCost, Finset.sum_boole]

theorem exponent_le_negative_mass (d : B → ℝ) (src dst : E → B)
    (η : ℝ) (hmargin : ∀ S : Finset B,
      subsetCost d src dst S ≤ -η * (S.card : ℝ)) (k : B → ℕ) :
    exponent d src dst k ≤ -η * ∑ v, (k v : ℝ) := by
  have hbounded : ∀ N : ℕ, ∀ k : B → ℕ, (∀ v, k v ≤ N) →
      exponent d src dst k ≤ -η * ∑ v, (k v : ℝ) := by
    intro N
    induction N with
    | zero =>
        intro k hk
        have : k = fun _ => 0 := funext fun v => Nat.eq_zero_of_le_zero (hk v)
        simp [this]
    | succ N ih =>
        intro k hk
        have hd : ∀ v, drop k v ≤ N := by intro v; have := hk v; dsimp [drop]; omega
        rw [exponent_drop, mass_drop]
        calc
          _ ≤ (-η * ∑ v, (drop k v : ℝ)) +
              (-η * ((levelSet k 0).card : ℝ)) :=
            add_le_add (ih (drop k) hd) (hmargin _)
          _ = _ := by ring
  exact hbounded (Finset.univ.sup k) k (fun v => Finset.le_sup (Finset.mem_univ v))

omit [DecidableEq B] in
theorem geometric_product_eq (η : ℝ) (k : B → ℕ) :
    (2 : ℝ) ^ (-η * ∑ v, (k v : ℝ)) =
      ∏ v, ((2 : ℝ) ^ (-η)) ^ k v := by
  rw [Finset.mul_sum, Real.rpow_sum_of_pos (by norm_num : 0 < (2 : ℝ))]
  apply Finset.prod_congr rfl
  intro v _
  rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]

theorem dyadicWeight_le_geometric_product (d : B → ℝ) (src dst : E → B)
    (η : ℝ) (hmargin : ∀ S : Finset B,
      subsetCost d src dst S ≤ -η * (S.card : ℝ)) (k : B → ℕ) :
    dyadicWeight d src dst k ≤ ∏ v, ((2 : ℝ) ^ (-η)) ^ k v := by
  rw [←geometric_product_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (exponent_le_negative_mass d src dst η hmargin k)

omit [DecidableEq B] in
theorem summable_geometric_product (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : B → ℕ => ∏ v, q ^ k v) := by
  classical
  have he : Measure.pi (fun _ : B => (Measure.count : Measure ℕ)) = Measure.count := by
    apply Measure.ext_of_singleton
    intro k
    rw [←Set.univ_pi_singleton k, Measure.pi_pi, Set.univ_pi_singleton]
    simp
  have hi : ∀ _ : B, Integrable (fun n : ℕ => q ^ n) Measure.count := by
    intro _
    apply integrable_count_iff.mpr
    simpa only [Real.norm_of_nonneg (pow_nonneg hq0 _)] using
      summable_geometric_of_lt_one hq0 hq1
  have h := Integrable.fintype_prod hi
  rw [he, integrable_count_iff] at h
  simpa only [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg hq0 _)] using h

theorem summable_dyadicWeight_of_subset_cost_negative
    (d : B → ℝ) (src dst : E → B)
    (hneg : ∀ S : Finset B, S.Nonempty → subsetCost d src dst S < 0) :
    Summable (dyadicWeight d src dst) := by
  obtain ⟨η, hη, hmargin⟩ := exists_uniform_negative_margin d src dst hneg
  have hs := summable_geometric_product (B := B) ((2 : ℝ) ^ (-η))
    (Real.rpow_pos_of_pos (by norm_num) _).le
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hη))
  exact Summable.of_nonneg_of_le (fun k => (dyadicWeight_pos d src dst k).le)
    (dyadicWeight_le_geometric_product d src dst η hmargin) hs

def subsetRay (S : Finset B) (n : ℕ) (v : B) : ℕ := if v ∈ S then n else 0

omit [Fintype B] in
theorem subsetRay_injective {S : Finset B} (hS : S.Nonempty) :
    Function.Injective (subsetRay S) := by
  obtain ⟨v, hv⟩ := hS
  intro n m h
  have hh := congrFun h v
  simpa [subsetRay, hv] using hh

theorem exponent_subsetRay (d : B → ℝ) (src dst : E → B)
    (S : Finset B) (n : ℕ) :
    exponent d src dst (subsetRay S n) = subsetCost d src dst S * (n : ℝ) := by
  classical
  unfold exponent subsetCost
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · simp [subsetRay, Finset.sum_ite_mem]
  · apply Finset.sum_congr rfl
    intro e _
    by_cases hs : src e ∈ S <;> by_cases ht : dst e ∈ S <;> simp [subsetRay, hs, ht]

theorem dyadicWeight_subsetRay (d : B → ℝ) (src dst : E → B)
    (S : Finset B) (n : ℕ) :
    dyadicWeight d src dst (subsetRay S n) = ((2 : ℝ) ^ subsetCost d src dst S) ^ n := by
  rw [dyadicWeight, exponent_subsetRay, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    Real.rpow_natCast]

theorem subset_cost_negative_of_summable_dyadicWeight
    (d : B → ℝ) (src dst : E → B) (hs : Summable (dyadicWeight d src dst))
    (S : Finset B) (hS : S.Nonempty) : subsetCost d src dst S < 0 := by
  have hr := hs.comp_injective (subsetRay_injective hS)
  change Summable (fun n : ℕ => dyadicWeight d src dst (subsetRay S n)) at hr
  simp_rw [dyadicWeight_subsetRay] at hr
  have hp := summable_geometric_iff_norm_lt_one.mp hr
  have hp' : (2 : ℝ) ^ subsetCost d src dst S < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos
      (by norm_num : 0 < (2 : ℝ)) _)] using hp
  rcases (Real.rpow_lt_one_iff_of_pos (by norm_num : 0 < (2 : ℝ))).mp hp' with h | h
  · exact h.2
  · norm_num at h

/-- The full necessary-and-sufficient subset criterion. No simplicity or
loop-free assumption is imposed on the finite edge family. -/
theorem summable_dyadicWeight_iff
    (d : B → ℝ) (src dst : E → B) :
    Summable (dyadicWeight d src dst) ↔
      ∀ S : Finset B, S.Nonempty → subsetCost d src dst S < 0 := by
  constructor
  · exact subset_cost_negative_of_summable_dyadicWeight d src dst
  · exact summable_dyadicWeight_of_subset_cost_negative d src dst

/-- The same criterion with the manuscript's explicit internal-edge count. -/
theorem summable_dyadicWeight_iff_internal_edge_count
    (d : B → ℝ) (src dst : E → B) :
    Summable (fun k : B → ℕ => (2 : ℝ) ^
      ((∑ v, d v * (k v : ℝ)) +
        ∑ e, ((min (k (src e)) (k (dst e)) : ℕ) : ℝ))) ↔
      ∀ S : Finset B, S.Nonempty →
        (∑ v ∈ S, d v) +
          ((Finset.univ.filter fun e => src e ∈ S ∧ dst e ∈ S).card : ℝ) < 0 := by
  change Summable (dyadicWeight d src dst) ↔ _
  rw [summable_dyadicWeight_iff]
  simp_rw [subsetCost_eq_sum_add_internal_edge_count]

theorem not_summable_dyadicWeight_of_nonnegative_subset
    (d : B → ℝ) (src dst : E → B) (S : Finset B) (hS : S.Nonempty)
    (hcost : 0 ≤ subsetCost d src dst S) : ¬Summable (dyadicWeight d src dst) := by
  intro hs
  exact (not_lt_of_ge hcost) (subset_cost_negative_of_summable_dyadicWeight d src dst hs S hS)

/-- Two opposite angular shifts give one contracted block and one zero-mode
loop. The block has degree `1 + (p + q - 16) / 3`. -/
theorem two_opposite_shifts_dyadic_iff (p q : ℝ) :
    Summable (dyadicWeight (fun _ : Fin 1 => 1 + (p + q - 16) / 3)
      (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => (0 : Fin 1))) ↔
      p + q < 10 := by
  rw [summable_dyadicWeight_iff]
  constructor
  · intro h
    have hh := h Finset.univ (by simp)
    simp [subsetCost] at hh
    linarith
  · intro h S hS
    fin_cases S
    all_goals simp_all [subsetCost]
    all_goals linarith

/-- Four alternating shifts give two two-vertex blocks and two distinct
zero-mode edges joining them. This retains both edge multiplicities. -/
theorem four_alternating_shifts_dyadic_iff (P Q : ℝ) :
    Summable (dyadicWeight
      (fun v : Fin 2 => if v = 0 then (P - 13) / 3 else (Q - 13) / 3)
      (fun _ : Fin 2 => (0 : Fin 2)) (fun _ : Fin 2 => (1 : Fin 2))) ↔
      P < 13 ∧ Q < 13 ∧ P + Q < 20 := by
  rw [summable_dyadicWeight_iff]
  constructor
  · intro h
    have h0 := h {0} (by simp)
    have h1 := h {1} (by simp)
    have hu := h Finset.univ (by simp)
    norm_num [subsetCost, Fin.sum_univ_two] at h0 h1 hu
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hP, hQ, hPQ⟩ S hS
    fin_cases S
    all_goals norm_num [subsetCost, Fin.sum_univ_two] at *
    all_goals linarith

end UV.ExpandedNormalWord
