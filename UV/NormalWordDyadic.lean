import UV.ContinueWilsonGraphHopSum

/-! Exceptional angular sectors of a scalar word. Each block has its own
dyadic height. Each neutral interval contributes a minimum of its incident
heights. Edge indices keep self-loops and repeated edges distinct. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace UV.NormalWord

variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E]

def boxExponent (d : B → ℝ) (left right : E → B) (k : B → ℕ) : ℝ :=
  (∑ b, (k b : ℝ)*d b) + ∑ e, ((min (k (left e)) (k (right e)) : ℕ) : ℝ)

def cutExponent (d : B → ℝ) (left right : E → B) (S : Finset B) : ℝ :=
  (∑ b ∈ S, d b) + ∑ e, if left e ∈ S ∧ right e ∈ S then (1:ℝ) else 0

private theorem clipped_step (k N : ℕ) :
    (min k (N+1) : ℕ) = min k N + if N < k then 1 else 0 := by
  split <;> omega

/-- Adding one layer of boxes adds exactly the exponent of the blocks
present at that layer, including every internal neutral edge once. -/
theorem layer_step (d : B → ℝ) (left right : E → B) (k : B → ℕ) (N : ℕ) :
    boxExponent d left right (fun b => min (k b) (N+1)) =
      boxExponent d left right (fun b => min (k b) N) +
        cutExponent d left right (univ.filter fun b => N < k b) := by
  classical
  simp only [boxExponent,cutExponent,mem_filter,mem_univ,true_and,Finset.sum_filter]
  have hv (b : B) : ((min (k b) (N+1) : ℕ) : ℝ)*d b =
      (min (k b) N : ℕ)*d b + (if N < k b then d b else 0) := by
    rw [clipped_step]
    split_ifs <;> push_cast <;> ring
  have hmin (a b n : ℕ) : min (min a n) (min b n) = min (min a b) n := by omega
  have he (e : E) : ((min (min (k (left e)) (N+1)) (min (k (right e)) (N+1)) : ℕ) : ℝ) =
      (min (min (k (left e)) N) (min (k (right e)) N) : ℕ) +
        if N < k (left e) ∧ N < k (right e) then 1 else 0 := by
    rw [hmin,hmin,clipped_step]
    simp only [lt_min_iff]
    split_ifs <;> push_cast <;> ring
  simp only [hv,he,Finset.sum_add_distrib]
  ring

private theorem box_nonpos (d : B → ℝ) (left right : E → B)
    (h : ∀ S, cutExponent d left right S ≤ 0) (k : B → ℕ) :
    boxExponent d left right k ≤ 0 := by
  classical
  have hclip (N : ℕ) : boxExponent d left right (fun b => min (k b) N) ≤ 0 := by
    induction N with
    | zero => simp [boxExponent]
    | succ N ih => rw [layer_step]; exact add_nonpos ih (h _)
  have ht (b : B) : min (k b) (univ.sup k) = k b := min_eq_left (le_sup (f := k) (mem_univ b))
  simpa only [ht] using hclip (univ.sup k)

theorem box_ray (d : B → ℝ) (left right : E → B) (S : Finset B) (n : ℕ) :
    boxExponent d left right (fun b => if b ∈ S then n else 0) = n * cutExponent d left right S := by
  classical
  rw [boxExponent,cutExponent,mul_add,Finset.mul_sum,Finset.mul_sum]
  have hv (b : B) : ((if b ∈ S then n else 0 : ℕ):ℝ)*d b = if b ∈ S then n*d b else 0 := by
    split_ifs <;> simp
  have he (e : E) : ((min (if left e ∈ S then n else 0) (if right e ∈ S then n else 0) : ℕ):ℝ) =
      n * (if left e ∈ S ∧ right e ∈ S then (1:ℝ) else 0) := by
    by_cases hl : left e ∈ S <;> by_cases hr : right e ∈ S <;> simp [hl,hr]
  simp only [hv,he,←Finset.sum_filter,filter_mem_eq_inter,univ_inter]

/-- The dyadic box sum is absolutely finite exactly when every nonempty
set of blocks pays a strictly negative exponent. Equality already gives
a divergent subsequence of disjoint boxes. -/
theorem box_summable_iff (d : B → ℝ) (left right : E → B) :
    Summable (fun k : B → ℕ => (2 : ℝ) ^ boxExponent d left right k) ↔
      ∀ S : Finset B, S.Nonempty → cutExponent d left right S < 0 := by
  classical
  constructor
  · intro hs S hS
    by_contra! hcut
    let ray := fun (n : ℕ) (b : B) => if b ∈ S then n else 0
    obtain ⟨b,hb⟩ := hS
    have hinj : Function.Injective ray := fun i j h => by
      simpa [ray,hb] using congrFun h b
    have hnull := (hs.comp_injective hinj).tendsto_atTop_zero
    have hle : ∀ n : ℕ, (1:ℝ) ≤ (2:ℝ)^boxExponent d left right (ray n) := by
      intro n
      rw [show boxExponent d left right (ray n) = _ from box_ray d left right S n]
      exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hcut)
    have : (1:ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hnull hle
    linarith
  · intro hc
    let margin := fun S : Finset B => if S.Nonempty then -cutExponent d left right S / S.card else 1
    obtain ⟨S,_,hmin⟩ := univ.exists_min_image margin univ_nonempty
    let ε := margin S
    have hε : 0 < ε := by
      dsimp [ε,margin]
      split_ifs with h
      · exact div_pos (neg_pos.mpr (hc _ h)) (Nat.cast_pos.mpr (card_pos.mpr h))
      · norm_num
    have hshift (T : Finset B) : cutExponent (fun b => d b + ε) left right T ≤ 0 := by
      by_cases hT : T.Nonempty
      · have hm : ε ≤ -cutExponent d left right T / T.card := by
          simpa [ε,margin,hT] using hmin T (mem_univ _)
        have hb := (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hT))).mp hm
        simp only [cutExponent,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at *
        linarith only [hb,mul_comm ε (T.card:ℝ)]
      · simp [not_nonempty_iff_eq_empty.mp hT,cutExponent]
    let q := (2:ℝ)^(-ε)
    have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε)
    have hmajor := UV.wilson_summable_product (V := B) (g := fun (_ : B) (n : ℕ) => q^n)
      (fun _ _ => pow_nonneg hq.le _) (fun _ => summable_geometric_of_lt_one hq.le hq')
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by norm_num) _) ?_ hmajor
    intro k
    have hbound := box_nonpos (fun b => d b+ε) left right hshift k
    have hcost : boxExponent d left right k ≤ ∑ b, -ε*(k b:ℝ) := by
      simp only [boxExponent,mul_add,Finset.sum_add_distrib] at hbound ⊢
      simp only [neg_mul,Finset.sum_neg_distrib]
      simpa only [mul_comm ε] using (show (∑ b, (k b:ℝ)*d b) +
        (∑ e, ((min (k (left e)) (k (right e)) : ℕ) : ℝ)) ≤ -(∑ b, (k b:ℝ)*ε) by linarith only [hbound])
    calc
      _ ≤ (2:ℝ)^(∑ b, -ε*(k b:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hcost
      _ = _ := by
        rw [Real.rpow_sum_of_pos (by norm_num)]
        exact Finset.prod_congr rfl fun b _ => by rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]

end UV.NormalWord
