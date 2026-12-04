import UV.ExpandedNormalWordUnitBoxes

/-! The exponentially confined mixed kernel and its exact unit-lattice
integrability reduction. All unit-box comparisons are proved here.
The charged-component contraction is a separate combinatorial step.
-/

noncomputable section
open Real MeasureTheory Set
open scoped BigOperators

namespace UV.ExpandedNormalWord

variable {V C Z : Type*} [Fintype V] [Fintype C] [Fintype Z]

def chargeVariation (src dst : C → V) (x : V → ℝ) : ℝ :=
  ∑ e, |x (src e) - x (dst e)|

def mixedModel (c : ℝ) (a : V → ℝ) (src dst : C → V)
    (src₀ dst₀ : Z → V) (x : V → ℝ) : ℝ :=
  (∏ v, (1 + x v) ^ a v) * exp (-c * chargeVariation src dst x) *
    ∏ e, min (1 + x (src₀ e)) (1 + x (dst₀ e))

def mixedLatticeWeight (c : ℝ) (a : V → ℝ) (src dst : C → V)
    (src₀ dst₀ : Z → V) (k : V → ℕ) : ℝ :=
  mixedModel c a src dst src₀ dst₀ (fun v => (k v : ℝ))

def mixedLowerConstant (c : ℝ) (a : V → ℝ) (chargeCount : ℕ) : ℝ :=
  (∏ v, (2 : ℝ) ^ (-|a v|)) * exp (-2 * c * chargeCount)

def mixedUpperConstant (c : ℝ) (a : V → ℝ) (chargeCount zeroCount : ℕ) : ℝ :=
  (∏ v, (2 : ℝ) ^ |a v|) * exp (2 * c * chargeCount) * (2 : ℝ) ^ zeroCount

theorem mixedLowerConstant_pos (c : ℝ) (a : V → ℝ) (n : ℕ) :
    0 < mixedLowerConstant c a n :=
  mul_pos (Finset.prod_pos fun _ _ => rpow_pos_of_pos (by norm_num) _) (exp_pos _)

theorem mixedUpperConstant_pos (c : ℝ) (a : V → ℝ) (n m : ℕ) :
    0 < mixedUpperConstant c a n m :=
  mul_pos (mul_pos (Finset.prod_pos fun _ _ => rpow_pos_of_pos (by norm_num) _)
    (exp_pos _)) (pow_pos (by norm_num) _)

omit [Fintype V] in
theorem chargeVariation_nonneg (src dst : C → V) (x : V → ℝ) :
    0 ≤ chargeVariation src dst x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem measurable_mixedModel (c : ℝ) (a : V → ℝ) (src dst : C → V)
    (src₀ dst₀ : Z → V) : Measurable (mixedModel c a src dst src₀ dst₀) := by
  unfold mixedModel chargeVariation
  fun_prop

theorem mixedModel_pos (c : ℝ) (a : V → ℝ) (src dst : C → V)
    (src₀ dst₀ : Z → V) {x : V → ℝ} (hx : x ∈ nonnegativeBlockDomain) :
    0 < mixedModel c a src dst src₀ dst₀ x := by
  have hp (v) : 0 < 1 + x v := by
    have hx0 : 0 ≤ x v := hx v (mem_univ v)
    linarith
  exact mul_pos (mul_pos (Finset.prod_pos fun v _ => rpow_pos_of_pos (hp v) _)
    (exp_pos _)) (Finset.prod_pos fun e _ => lt_min (hp _) (hp _))

theorem mixedLatticeWeight_pos (c : ℝ) (a : V → ℝ) (src dst : C → V)
    (src₀ dst₀ : Z → V) (k : V → ℕ) :
    0 < mixedLatticeWeight c a src dst src₀ dst₀ k :=
  mixedModel_pos c a src dst src₀ dst₀
    (fun v _ => (show (0 : ℝ) ≤ (k v : ℝ) from Nat.cast_nonneg (k v)))

omit [Fintype V] in
theorem unitBox_edge_variation {k : V → ℕ} {x : V → ℝ}
    (hx : x ∈ unitBox k) (u v : V) :
    |x u - x v| ≤ |(k u : ℝ) - k v| + 2 ∧
      |(k u : ℝ) - k v| ≤ |x u - x v| + 2 := by
  have hcoord (w : V) : |x w - (k w : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (mem_unitBox.mp hx w).1)]
    linarith [(mem_unitBox.mp hx w).2]
  have hu := hcoord u
  have hv := hcoord v
  constructor
  · have h₁ := abs_sub_le (x u) (k u : ℝ) (x v)
    have h₂ := abs_sub_le (k u : ℝ) (k v : ℝ) (x v)
    rw [abs_sub_comm (k v : ℝ) (x v)] at h₂
    linarith
  · have h₁ := abs_sub_le (k u : ℝ) (x u) (k v : ℝ)
    have h₂ := abs_sub_le (x u) (x v) (k v : ℝ)
    rw [abs_sub_comm (k u : ℝ) (x u)] at h₁
    linarith

omit [Fintype V] in
theorem unitBox_chargeVariation (src dst : C → V) {k : V → ℕ} {x : V → ℝ}
    (hx : x ∈ unitBox k) :
    chargeVariation src dst x ≤ chargeVariation src dst (fun v => (k v : ℝ)) +
        2 * Fintype.card C ∧
      chargeVariation src dst (fun v => (k v : ℝ)) ≤ chargeVariation src dst x +
        2 * Fintype.card C := by
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ)
      (fun e _ => (unitBox_edge_variation hx (src e) (dst e)).1)
    simpa only [chargeVariation, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_comm] using h
  · have h := Finset.sum_le_sum (s := Finset.univ)
      (fun e _ => (unitBox_edge_variation hx (src e) (dst e)).2)
    simpa only [chargeVariation, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_comm] using h

theorem mixedModel_unitBox_bounds (c : ℝ) (hc : 0 ≤ c) (a : V → ℝ)
    (src dst : C → V) (src₀ dst₀ : Z → V) (k : V → ℕ)
    {x : V → ℝ} (hx : x ∈ unitBox k) :
    mixedLowerConstant c a (Fintype.card C) *
        mixedLatticeWeight c a src dst src₀ dst₀ k ≤ mixedModel c a src dst src₀ dst₀ x ∧
      mixedModel c a src dst src₀ dst₀ x ≤
        mixedUpperConstant c a (Fintype.card C) (Fintype.card Z) *
          mixedLatticeWeight c a src dst src₀ dst₀ k := by
  have hk (v) : 0 < 1 + (k v : ℝ) := by positivity
  have hxpos (v) : 0 < 1 + x v := by
    have hh := (mem_unitBox.mp hx v).1
    have hn : 0 ≤ (k v : ℝ) := Nat.cast_nonneg _
    linarith
  have hlo (v) : 1 + (k v : ℝ) ≤ 1 + x v :=
    add_le_add_left (mem_unitBox.mp hx v).1 1
  have hhi (v) : 1 + x v ≤ 2 * (1 + (k v : ℝ)) := by
    have hh := (mem_unitBox.mp hx v).2
    have hn : 0 ≤ (k v : ℝ) := Nat.cast_nonneg _
    linarith
  have hp (v) := rpow_dyadic_comparison (a v) (1 + (k v : ℝ)) (1 + x v)
    (hk v) (hlo v) (hhi v)
  have hVL : (∏ v, (2 : ℝ) ^ (-|a v|)) * (∏ v, (1 + (k v : ℝ)) ^ a v) ≤
      ∏ v, (1 + x v) ^ a v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun v _ => mul_nonneg (rpow_pos_of_pos (by norm_num) _).le
      (rpow_pos_of_pos (hk v) _).le) (fun v _ => (hp v).1)
  have hVU : (∏ v, (1 + x v) ^ a v) ≤
      (∏ v, (2 : ℝ) ^ |a v|) * (∏ v, (1 + (k v : ℝ)) ^ a v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun v _ => (rpow_pos_of_pos (hxpos v) _).le)
      (fun v _ => (hp v).2)
  have hT := unitBox_chargeVariation src dst hx
  have hEL : exp (-2 * c * Fintype.card C) *
      exp (-c * chargeVariation src dst (fun v => (k v : ℝ))) ≤
        exp (-c * chargeVariation src dst x) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hT.1 hc
    nlinarith
  have hEU : exp (-c * chargeVariation src dst x) ≤
      exp (2 * c * Fintype.card C) *
        exp (-c * chargeVariation src dst (fun v => (k v : ℝ))) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hT.2 hc
    nlinarith
  have hZL : (∏ e, min (1 + (k (src₀ e) : ℝ)) (1 + (k (dst₀ e) : ℝ))) ≤
      ∏ e, min (1 + x (src₀ e)) (1 + x (dst₀ e)) :=
    Finset.prod_le_prod (fun e _ => (lt_min (hk _) (hk _)).le)
      (fun e _ => min_le_min (hlo _) (hlo _))
  have hZU : (∏ e, min (1 + x (src₀ e)) (1 + x (dst₀ e))) ≤
      (2 : ℝ) ^ Fintype.card Z *
        ∏ e, min (1 + (k (src₀ e) : ℝ)) (1 + (k (dst₀ e) : ℝ)) := by
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset Z))
      (fun e _ => (lt_min (hxpos _) (hxpos _)).le)
      (fun e _ => min_scaled_upper _ _ _ _ (hhi (src₀ e)) (hhi (dst₀ e)))
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using h
  have hVk : 0 ≤ ∏ v, (1 + (k v : ℝ)) ^ a v :=
    Finset.prod_nonneg fun v _ => (rpow_pos_of_pos (hk v) _).le
  have hVx : 0 ≤ ∏ v, (1 + x v) ^ a v :=
    Finset.prod_nonneg fun v _ => (rpow_pos_of_pos (hxpos v) _).le
  have hA : 0 ≤ ∏ v, (2 : ℝ) ^ |a v| :=
    Finset.prod_nonneg fun _ _ => (rpow_pos_of_pos (by norm_num) _).le
  constructor
  · calc
      _ = ((∏ v, (2 : ℝ) ^ (-|a v|)) * (∏ v, (1 + (k v : ℝ)) ^ a v)) *
          (exp (-2 * c * Fintype.card C) *
            exp (-c * chargeVariation src dst (fun v => (k v : ℝ)))) *
          (∏ e, min (1 + (k (src₀ e) : ℝ)) (1 + (k (dst₀ e) : ℝ))) := by
        unfold mixedLowerConstant mixedLatticeWeight mixedModel
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul hVL hEL (by positivity) hVx) hZL
        (Finset.prod_nonneg fun e _ => (lt_min (hk _) (hk _)).le)
        (mul_nonneg hVx (exp_pos _).le)
  · calc
      _ ≤ ((∏ v, (2 : ℝ) ^ |a v|) * (∏ v, (1 + (k v : ℝ)) ^ a v)) *
          (exp (2 * c * Fintype.card C) *
            exp (-c * chargeVariation src dst (fun v => (k v : ℝ)))) *
          ((2 : ℝ) ^ Fintype.card Z *
            ∏ e, min (1 + (k (src₀ e) : ℝ)) (1 + (k (dst₀ e) : ℝ))) :=
        mul_le_mul (mul_le_mul hVU hEU (exp_pos _).le (mul_nonneg hA hVk)) hZU
          (Finset.prod_nonneg fun e _ => (lt_min (hxpos _) (hxpos _)).le)
          (mul_nonneg (mul_nonneg hA hVk) (by positivity))
      _ = _ := by
        unfold mixedUpperConstant mixedLatticeWeight mixedModel
        ring

theorem integrableOn_mixedModel_iff_summable (c : ℝ) (hc : 0 ≤ c) (a : V → ℝ)
    (src dst : C → V) (src₀ dst₀ : Z → V) :
    IntegrableOn (mixedModel c a src dst src₀ dst₀) nonnegativeBlockDomain ↔
      Summable (mixedLatticeWeight c a src dst src₀ dst₀) :=
  integrableOn_iff_summable_of_unitBox_bounds _ _
    (mixedLowerConstant c a (Fintype.card C))
    (mixedUpperConstant c a (Fintype.card C) (Fintype.card Z))
    (measurable_mixedModel c a src dst src₀ dst₀)
    (fun _ hx => (mixedModel_pos c a src dst src₀ dst₀ hx).le)
    (fun k => (mixedLatticeWeight_pos c a src dst src₀ dst₀ k).le)
    (mixedLowerConstant_pos c a _) (fun k _ hx => mixedModel_unitBox_bounds c hc a src dst src₀ dst₀ k hx)

/-- The ordinary integer-lattice form of the already-proved exact block
criterion. This is the block series used by charged-component contraction. -/
theorem summable_unitBlockWeight_iff_subset_cost_negative [DecidableEq V]
    (d : V → ℝ) (src₀ dst₀ : Z → V) :
    Summable (fun k : V → ℕ => shiftedBlockKernel d src₀ dst₀ (fun v => (k v : ℝ))) ↔
      ∀ S : Finset V, S.Nonempty → subsetCost d src₀ dst₀ S < 0 := by
  have h := integrableOn_mixedModel_iff_summable (C := Empty) 1 (by norm_num)
    (fun v => d v - 1) (fun e : Empty => e.elim) (fun e : Empty => e.elim) src₀ dst₀
  have hf : mixedModel 1 (fun v => d v - 1)
      (fun e : Empty => e.elim) (fun e : Empty => e.elim) src₀ dst₀ =
      shiftedBlockKernel d src₀ dst₀ := by
    funext x
    simp [mixedModel, chargeVariation, shiftedBlockKernel]
  have hw : mixedLatticeWeight 1 (fun v => d v - 1)
      (fun e : Empty => e.elim) (fun e : Empty => e.elim) src₀ dst₀ =
      (fun k : V → ℕ => shiftedBlockKernel d src₀ dst₀ (fun v => (k v : ℝ))) := by
    funext k
    change mixedModel _ _ _ _ _ _ _ = _
    rw [hf]
  rw [hf, hw] at h
  exact h.symm.trans (integrableOn_shiftedBlockKernel_iff_subset_cost_negative d src₀ dst₀)

end UV.ExpandedNormalWord
